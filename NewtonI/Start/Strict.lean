import NewtonI.Start.Clear

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Start
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start Reduction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 1200
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V}

open NewtonI.Particles Physical Physical.Trial Weights Timing
variable {U : Cover.Family} {P : Trial U} {e₀ f₀ : Edge U.n}
  {i j : Fin U.n} {l : PairId U.n} {S : Ranks}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

lemma tiny_in (P : Trial U) (h : U.b = P.N^κ)
    (u : P.P.tiny e₀) : key e₀ ∈ special P.N κ P.P.x := by
  rw [←set_at_start,marked,Finset.mem_filter]
  refine ⟨Finset.mem_univ _,key_ne e₀,?_⟩
  rw [label,edge_key,Real.rpow_add P.nn]
  change (P.P.pulse e₀.ne).Q ≤ _
  rw [P.P.pulseQ]
  change Particles.speedScale P.P.x e₀.l e₀.r ≤ Pair.scale U.n * U.b at u
  rw [h,Pair.scale,neg_div] at u
  exact u

structure Clear (P : Trial U) (S : Ranks) (b α ξ : ℝ) : Prop where
  localClear : P.localClear
  cycles : ∀ {a b' : ℝ}, a ≤ 1/100 → b ≤ b' → ∀ k ε,
    ¬ Sync.Test (· ≤ ·) ⊤ P.eventQ P.eventW k (P.N^(-a)) (P.N^b') ε
  ranks : ∀ c B, P.rankClear S c B
  stars : ∀ c B, P.starClear S c B α ξ

theorem strict (z : P.P.s = 0)
    (s : Safe F U.n S.r P.P.a.A₀ b P.L.sigma S.δ κ ξ P.P.x)
    (h : U.b = P.N^κ) (hb : b ≤ P.L.sigma/2)
    (ln : P.P.a.A₀ * Real.log P.N ≤ P.N^(P.L.sigma/4))
    (hz : S.ζ ≤ 1/100) (hn : S.ν ≤ 1/100) (hk : 200 ≤ S.K)
    (ap : 0 ≤ α) (ha : α ≤ 1/100) :
    Clear P S b α ξ := by
  refine ⟨local_zero z s.regular s.good hb ln,fun v w => cycle_zero z s.regular s.good v w,?_,?_⟩
  · intro c B g hg
    rw [rankZ,set_at_start,price_at_start z s.regular]
    exact s.ranks _ _ c B S.ζ S.ν S.K g hz hn hk hg
  intro c B e he
  have p := tiny_strict s.big s.a s.log s.b₀.le s.b₁ hn s.small s.regular s.good s.star
    (tiny_in P h he) (dimer e) (dimer_mem.mp le_rfl) (blockCount P.N) c B hz ap ha
  rw [starZ,set_at_start,price_at_start z s.regular,physical_w z s.regular e]
  exact p

end
end NewtonI.Start



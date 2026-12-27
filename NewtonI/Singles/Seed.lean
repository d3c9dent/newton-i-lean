import NewtonI.Singles.Dimer

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

def seedZ (P : Trial A) (ch : FixedChoice bg err h₀) (e : Edge A.n) :=
  selectionZ (P.marked (nu bg)) (dimer e) (ranks bg err h₀).r (tilt P bg h₀ e)
    (P.paperWeight (ranks bg err h₀) ch.c ch.B)

lemma exp_small (ch : FixedChoice bg err h₀) :
    ∀ᶠ n : ℕ in atTop, Real.exp (1/(ch.c^2 * Real.log n)) ≤ 2 := by
  have ht : Tendsto (fun n : ℕ => ch.c^2 * Real.log n) atTop atTop :=
    Tendsto.const_mul_atTop (by have := ch.hc;positivity)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have u := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht
  exact u.rexp.eventually (ge_mem_nhds (by norm_num : Real.exp 0 < 2))

lemma seed_sum (P : Trial A) (ch : FixedChoice bg err h₀) (e : Edge A.n) :
    (∑ Y : Chart A with Y.1.sub = dimer e, P.paperWeight (ranks bg err h₀) ch.c ch.B Y) ≤
      seedZ P ch e := by
  let r := ranks bg err h₀
  let j := P.markRank r (dimer e)
  let f := fun g => tilt P bg h₀ e g *
    specifiedRankSum (P.marked r.ν) (dimer e) (P.paperWeight r ch.c ch.B) g
  have hs : j ∈ Finset.range (r.r+1) := by
    apply Finset.mem_range.mpr
    unfold j; rw [pair_rank]; have := r.range.2.1; split <;> omega
  have hp (g : ℕ) (_ : g ∈ Finset.range (r.r+1)) : 0 ≤ f g :=
    mul_nonneg (Real.rpow_pos_of_pos P.nn _).le (P.specified_nn r ch.c ch.B _ _)
  refine le_trans ?_ (Finset.single_le_sum hp hs)
  have h : tilt P bg h₀ e j = 1 := by simp [j,r,tilt,tilt29]
  unfold f
  rw [h,one_mul,specifiedRankSum,← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro Y hy
    have eq := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.ge,
      (P.rank_eq r Y).trans (congrArg (P.markRank r) eq)⟩
  exact fun Y _ _ => P.paper_nn r ch.c ch.B Y

lemma seed_half (P : Trial A) (ch : FixedChoice bg err h₀) (e : Edge A.n)
    (small : Real.exp (1/(ch.c^2 * Real.log P.N)) ≤ 2) :
    P.G.w e ≤ 2 * seedZ P ch e := by
  let r := ranks bg err h₀
  obtain ⟨z,hz⟩ := pair_path e
  have m := Branches.radius_two_sum (c:=ch.c) (B:=ch.B) (N:=P.N)
    (zero_lt_one.trans_le (P.cap_ge r)) _ (fun l => (P.event_pos l).le)
    _ P.part_nn P.part_sum (dimer e) (starEdge_connected e.ne)
    (starEdge_acyclic e.ne) z hz
  have es : (Set.toFinite (dimer e).edgeSet).toFinset = {key e} := by
    ext x; simp [dimer,Timing.key]
  have count : (dimer e).edgeSet.ncard = 1 := starEdge_ncard e.ne
  rw [es,Finset.prod_singleton,edge_weight,count,Nat.cast_one,one_pow] at m
  exact m.trans (mul_le_mul small (seed_sum P ch e)
    (Finset.sum_nonneg fun i _ => P.paper_nn r ch.c ch.B i) (by norm_num))

end
end NewtonI.Singles


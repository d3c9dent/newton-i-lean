import NewtonI.Stop.Conditions

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open Pair Weights Passage
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable (h : Prior P ch C₀) (ps : 0 < P.P.s)
include ps h

lemma first_rank : P.rankControl (ranks bg err h₀) ch.c ch.B :=
  P.first_rank _ ps (fun _ ht => (h _ ht).rank)

lemma first_star :
    P.starStop (ranks bg err h₀) ch.c ch.B (alpha bg) (xi bg err) :=
  P.first_star _ ps (fun _ ht => (h _ ht).stars)

lemma first_loop : P.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg) :=
  P.first_safe ps (fun _ ht => (h _ ht).loop)

lemma first_groups : P.pinCycles bg :=
  fun _ hi _ hj => P.first_safe ps (fun _ ht => (h _ ht).group _ hi _ hj)

lemma first_local (tree : ∀ e f, P.G.adj e f → P.G.w e * P.G.w f ≤ P.N^(1+P.L.deltaStar)) :
    P.G.Tests P.L := P.first_tests ps (fun _ ht => (h _ ht).localClear) tree

lemma first_pin (q : P.q = qChoice bg err h₀) (test : P.G.Tests P.L) (l : ℕ) (hl : l ≤ Gcut bg) :
    P.G.Tests (pinParam bg l) := by
  have u : P.G.Tests (testParams bg) := by rw [Trial.L,q] at test;exact test
  refine ⟨u.tree,u.weight,u.slow,u.spread,u.deflection,?_⟩
  intro e m b a d j v x y
  apply P.no_crossing (F:=fun T => (T.G.μ e).real (Icc m b))
    (G:=fun T => T.G.totalD e (Icc m b)) ps (P.c_omega _ measurableSet_Icc)
    (P.c_totalD _ measurableSet_Icc) _ y
  intro t ht w
  exact (h t ht).interval l hl e ⟨m,b,a,d,j,v,x,w⟩

omit ps h in
lemma take_limit {a b : ℝ → ℝ} (hp : 0 < P.P.s) (u : Continuous a) (v : Continuous b)
    (e : ∀ t ∈ Ico 0 P.P.s, a t < b t) : a P.P.s ≤ b P.P.s := by
  have ss : Ico 0 P.P.s ⊆ {t | a t ≤ b t} := fun t ht => (e t ht).le
  have w := closure_minimal ss (isClosed_le u v)
  rw [closure_Ico hp.ne] at w
  exact w (right_mem_Icc.mpr hp.le)

omit ps h in
lemma shorter_twice (P : Trial A) {t u : ℝ} (hu : u ≤ t) :
    (P.earlier t).earlier u = P.earlier u := by
  have eq : (P.earlier t).liveTime u = P.liveTime u := by
    change min (min P.P.s (max 0 t)) (max 0 u) = min P.P.s (max 0 u)
    rw [min_assoc,min_eq_right (max_le_max le_rfl hu)]
  unfold earlier at eq ⊢
  simp only [eq]

end
end NewtonI.Stop


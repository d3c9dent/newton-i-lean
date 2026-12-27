import CoulombR3.Section3.CoordinatesJacobi
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Set (Fin n)}

namespace Layout
variable (L : Layout V)

def adjust (ha : 0 ≤ a) (A : Path a (Op (State n))) (u : ℝ) :
    State n →L[ℝ] Phases V :=
  (undo (L.matrix ha A)).comp (L.source ha A u)

def green (ha : 0 ≤ a) (A : Path a (Op (State n))) (t u : ℝ) : Op (State n) :=
  kick ha A t u - (forward ha A t).comp (L.adjust ha A u)

lemma measurements (ha : 0 ≤ a) (A : Path a (Op (State n))) (fit : L.Fits a)
    (h : (L.matrix ha A).det ≠ 0) (u : ℝ) (x : State n) (i : V) :
    L.row i (L.green ha A (L.anchor i) u x) = 0 := by
  have t := right_inv h (L.source ha A u x)
  have e := congrFun t i
  change L.sample ha (solve ha A (put V (L.adjust ha A u x))) i =
    L.row i (kick ha A (L.anchor i) u x) at e
  rw [read L ha fit] at e
  rw [green,sub_apply,map_sub,ContinuousLinearMap.comp_apply,forward,ContinuousLinearMap.comp_apply,
    evolve,at_curve ha _ (show L.anchor i ∈ Icc 0 a from ⟨le_max_right _ _,fit i⟩),e,sub_self]

def diagonal (ha : 0 ≤ a) (A B : Path a (Op (State n))) (u : ℝ) :=
  tr ((curve ha B u).comp (L.green ha A u u))

lemma diagonal_eq (ha : 0 ≤ a) (A B : Path a (Op (State n))) (u : ℝ)
    (h : tr (curve ha B u) = 0) :
    L.diagonal ha A B u = -tr ((L.integrand ha A B u).comp (undo (L.matrix ha A))) := by
  let C := curve ha B u
  let W := undo (L.matrix ha A)
  let F := forward (V:=V) ha A u
  let J := L.source ha A u
  have eq : C.comp (L.green ha A u u) = C - (C.comp (F.comp W)).comp J := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply,green,sub_apply,kick_diag,map_sub]
    rfl
  change tr (C.comp (L.green ha A u u)) = _
  rw [eq]
  have sub : ∀ M N : Op (State n), tr (M-N) = tr M - tr N :=
    fun M N => map_sub (LinearMap.trace ℝ (State n)) M.toLinearMap N.toLinearMap
  rw [sub,show tr C = 0 from h,zero_sub,cycle]
  rfl

theorem detformula (ha : 0 ≤ a) (fit : L.Fits a)
    (A B : Path a (Op (State n))) (hB : ∀ u, tr (B u) = 0) (r : ℝ)
    (h : (L.matrix ha (stage A B r)).det ≠ 0) :
    IntegrableOn (L.diagonal ha (stage A B r) B) (Icc 0 a) ∧
    HasDerivAt (fun s => Real.log |(L.matrix ha (stage A B s)).det|)
      (-(∫ u in Icc 0 a, L.diagonal ha (stage A B r) B u)) r := by
  let C := stage A B r
  let W := undo (L.matrix ha C)
  let m := fun u => (L.integrand ha C B u).comp W
  have eq : L.diagonal ha C B = fun u => -tr (m u) :=
    funext fun u => L.diagonal_eq ha C B u (hB _)
  have x : ∀ v, ((L.firstVariation ha C B).comp W) v = ∫ u in Icc 0 a, m u v :=
    fun v => L.first_integral ha fit C B (W v)
  obtain ⟨i,e⟩ := trace_integral (X:=m) (fun v => L.integrand_int ha C B (W v)) x
  have d := jacobi (D:=fun s => L.matrix ha (stage A B s)) h (L.derivative ha A B r)
  change IntegrableOn (L.diagonal ha C B) (Icc 0 a) ∧ HasDerivAt _ (-(∫ u in Icc 0 a, L.diagonal ha C B u)) r
  simp only [eq,Real.log_abs,integral_neg,neg_neg,← e]
  exact ⟨i.neg,d⟩
end Layout

end
end CoulombR3.Section3.Coordinates

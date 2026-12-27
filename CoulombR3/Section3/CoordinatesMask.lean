import CoulombR3.Section3.CoordinatesFree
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


variable [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem evo_map (ha : 0 ≤ a) (A : Path a (Op E)) (B : Path a (Op F)) (J : E →L[ℝ] F)
    (h : ∀ t x, J (A t x) = B t (J x)) (x : E) {t : ℝ} (ht : t ∈ Icc 0 a) :
    J (evolution ha A t x) = evolution ha B t (J x) := by
  have u := ((fundamental ha A).solution x).map J
  have p : Prim a (fun t => J (evolution ha A t x))
      (fun t => curve ha B t (J (evolution ha A t x))) := u.congr ha fun t _ => h _ _
  exact (adapt ha B).unique p ((fundamental ha B).solution (J x)) (by rw [start,start]; rfl) ht

theorem step_map (ha : 0 ≤ a) (A : Path a (Op E)) (B : Path a (Op F)) (J : E →L[ℝ] F)
    (h : ∀ t x, J (A t x) = B t (J x)) (x : E) {t u : ℝ} (ht : t ∈ Icc 0 a) (hu : u ∈ Icc 0 a) :
    J (step ha A t u x) = step ha B t u (J x) := by
  have k := evo_map ha A B J h (back ha A u x) hu
  rw [evo_back] at k
  unfold step
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,evo_map ha A B J h _ ht,
    k,back_evo]

variable {V : Set (Fin n)}

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

variable {M : SimpleGraph V} {i j : V} {t u : ℝ}

def Shut (M : SimpleGraph V) (i : V) (x : State n) :=
  ∀ j : V, M.Reachable i j → x j = 0

def Separate (M : SimpleGraph V) (A : Path a (Op (State n))) :=
  ∀ t i x, Shut M i x → A t x i = 0

def mask (M : SimpleGraph V) (i : V) : Op (State n) :=
  ContinuousLinearMap.pi fun j => if ∃ k : V, k.val = j ∧ M.Reachable i k
    then ContinuousLinearMap.proj j else 0

lemma mask_val (M : SimpleGraph V) (i : V) (x : State n) (j : Fin n) :
    mask M i x j = if ∃ k : V, k.val = j ∧ M.Reachable i k then x j else 0 := by
  simp only [mask,ContinuousLinearMap.pi_apply]; split <;> rfl

lemma mask_apply (M : SimpleGraph V) {i j : V} (h : M.Reachable i j) (x : State n) :
    mask M i x j = x j := by rw [mask_val,ite_eq_left (show ∃ k : V, k.val = j ∧ M.Reachable i k
      from ⟨j,rfl,h⟩)]

lemma mask_zero (x : State n) : mask M i x = 0 ↔ Shut M i x := by
  constructor
  · intro h j hj
    rw [← mask_apply M hj x,h]
    rfl
  intro h
  funext j
  rw [mask_val]
  split
  · next e => obtain ⟨k,rfl,hk⟩ := e; exact h _ hk
  · rfl

lemma Separate.zero_step (h : Separate M A) {x : State n} (hx : Shut M i x) (ha : 0 ≤ a)
    (ht : t ∈ Icc 0 a) (hu : u ∈ Icc 0 a) : Shut M i (step ha A t u x) := by
  let B : Path a (Op (State n)) := ⟨fun t => (mask M i).comp (A t),by fun_prop⟩
  have e (t) (x) : mask M i (A t x) = B t (mask M i x) := by
    change mask M i (A t x) = mask M i (A t (mask M i x))
    rw [← sub_eq_zero,← map_sub,← map_sub,mask_zero]
    intro j hj
    exact h t j _ (fun k hk => by rw [Pi.sub_apply,mask_apply _ (hj.trans hk),sub_self])
  rw [← mask_zero,step_map ha A B _ e _ ht hu,(mask_zero _).mpr hx,map_zero]

lemma Separate.congr (h : Separate M A) {x y : State n} (ha : 0 ≤ a)
    (ht : t ∈ Icc 0 a) (hu : u ∈ Icc 0 a) (eq : ∀ j : V, M.Reachable i j → x j = y j) :
    step ha A t u x i = step ha A t u y i := by
  have q : Shut M i (x-y) := fun j hj => sub_eq_zero.mpr (eq j hj)
  have r := h.zero_step q ha ht hu i .rfl
  rwa [map_sub,Pi.sub_apply,sub_eq_zero] at r

end
end CoulombR3.Section3.Coordinates

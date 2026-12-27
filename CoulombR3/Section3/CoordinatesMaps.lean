import CoulombR3.Section3.CoordinatesFreeImp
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


open Sync PinMoment Reduction.Blocks
variable {P Q : GroupSystem n} {T : Twin P Q} {V : Set (Fin n)}
    {L : Layout V} {D : Path (duration P Q) (Op (State n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State n} {v : Seg (duration P Q)}


lemma double_integral {I : Set ℝ} {f : ℝ → ℝ} (w : (∫ t in I, |t-s| * f t) ≤ C) :
    (∫ t in I, |t-s| * (2*f t)) ≤ 2*C := by
  simp_rw [mul_left_comm _ (2:ℝ),integral_const_mul]
  exact mul_le_mul_of_nonneg_left w (by norm_num)

lemma twice_cont {I : Set ℝ} {f : ℝ → ℝ} (q : ContinuousOn f I) :
    ContinuousOn (fun t => 2*f t) I := continuousOn_const.mul q


lemma comp_int {J : Set ℝ} {z : ℝ → State n} (A : State n →L[ℝ] R3)
    (h : IntegrableOn z J) : IntegrableOn (fun v => A (z v)) J := A.integrable_comp h

lemma zeros (i j : Fin n) (z : State n) (eq : z i = z j) :
    sep i j z = 0 ∧ relative i j z = 0 := by
  change (z i).1 - (z j).1 = 0 ∧ (z i).2 - (z j).2 = 0
  rw [eq,sub_self,sub_self]
  simp


lemma arc_maps {X W : E →L[ℝ] R3} {A : ℝ → E →L[ℝ] R3} {Z : ℝ → E} {k : ℝ → ℝ}
    {s t C R : ℝ} (a1 : a ≤ 1) (c : 0 ≤ C) (hs : s ∈ Icc 0 a)
    (ht : t ∈ Icc 0 a) (iz : IntegrableOn Z (Icc 0 a)) (p : X (Z s) = 0 ∧ W (Z s) = 0)
    (fac : Continuous A) (kc : ContinuousOn k (Icc 0 a)) (kn : ∀ v ∈ Icc 0 a, 0 ≤ k v)
    (move : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a, X (Z v) - X (Z u) = ∫ r in u..v, W (Z r))
    (pr : 0 ≤ R)
    (ctrl : ∀ v ∈ Icc 0 a, ‖A v (Z v)‖ ≤ 2*k v * ‖X (Z v)‖)
    (rest : ∀ v, v = s ∨ between s t v →
      ‖W (Z v) - ∫ w in s..v, A w (Z w)‖ ≤ R)
    (total : (∫ t in Icc 0 a, |t-s| * k t) ≤ C) :
    ‖X (Z t)‖ ≤ gain (2*C) * R * |t-s| := by
  exact arc (X:=fun v => X (Z v)) (W:=fun v => W (Z v)) (F:=fun v => A v (Z v))
    a1 hs ht (C:=2*C) (by positivity) pr (W.integrable_comp iz) (on_apply fac.continuousOn iz)
    (k:=fun v => 2*k v) (twice_cont kc) (fun _ h => mul_nonneg (by norm_num) (kn _ h))
    move p.1 p.2 ctrl rest (double_integral (f:=k) total)

end
end CoulombR3.Section3.Coordinates

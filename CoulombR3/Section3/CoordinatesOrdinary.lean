import CoulombR3.Section3.CoordinatesCharge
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

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

variable {p q : V} {F : Path a (Op R3)} {k w : ℝ → ℝ} {s : ℝ}

variable {t u r K m c : ℝ}
namespace Layout

def Silent (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (p q : V) :=
  ∀ u, L.off a u → ∀ i, i = p ∨ i = q →
    ∀ x, sep p q (L.column ha A u i x u) = 0

lemma Silent.delay (z : L.Silent ha A p q) (d : Dynamic A) (b : L.Bound ha A X)
    (hu : L.off a u) (ht : t ∈ Icc 0 a) {i : V} (hi : i = p ∨ i = q) (x : R3) :
    ‖sep p q (L.column ha A u i x t)‖ ≤ 2*X*|t-u| *‖x‖ := by
  let D := (sep p q).comp ((L.green ha A t u).comp (fire i))
  have h : ‖D‖ ≤ 2*X*|t-u| := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity [b.1])
    intro v hv
    let w := L.column ha A u i v
    change ‖sep p q (w t)‖ ≤ _
    rw [← sub_zero (sep p q (w t)),← show sep p q (w u) = 0 from z _ hu i hi v,
      show sep p q (w t) - sep p q (w u) =
        (pos p (w t) - pos p (w u)) - (pos q (w t) - pos q (w u)) from sub_sub_sub_comm ..,
      mul_assoc,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (b.travel d hu hv.le i p (Ioo_subset_Icc_self hu.1) ht)
      (b.travel d hu hv.le i q (Ioo_subset_Icc_self hu.1) ht))
  exact D.le_of_opNorm_le h x

lemma Silent.point (z : L.Silent ha A p q) (d : Dynamic A) (b : L.Bound ha A X)
    (hu : L.off a u) (ht : t ∈ Icc 0 a) (w : ℝ → State n) (F : Path a (Op R3))
    (hr : |r| ≤ 1) :
    ‖sep p q (L.green ha A t u (r • curve ha (boost (pair p q F)) u (w u)))‖ ≤
      2*X*|t-u| *mass ha (pair p q F) w u := by
  rw [boost_apply,map_smul,map_smul,norm_smul,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) hr).trans
  rw [map_sum,map_sum,mass,Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i = p ∨ i = q
  · exact z.delay d b hu ht h _
  push Not at h
  have e : pair p q F i = 0 := by simp [pair,h.1,h.2]
  simp [e,curve]

lemma Bound.pair_mass (b : L.Bound ha A Y) (i : V) {x : R3} (hx : ‖x‖ ≤ 1)
    (hu : L.off a u) (ht : t ∈ Icc 0 a) (p q : V) (m : Dominates F k) :
    mass ha (pair p q F) (L.column ha A u i x) t ≤ 4*Y*k t := by
  have h := (b.constant p q) u hu i x hx t ht
  rw [mul_one] at h
  have v : ‖curve ha F t‖ ≤ k t := by rw [at_curve ha F ht]; exact m.2 _
  rw [show 4*Y*k t = 2*(k t*(2*Y)) by ring]
  exact pair_sum_le p q F (projIcc 0 a ha t) (fun _ => L.column ha A u i x t)
    (fun _ => ((curve ha F t).le_of_opNorm_le v _).trans
      (mul_le_mul_of_nonneg_left h (m.nonneg ht)))

lemma moment_int (m : Dominates F k) (t : ℝ) :
    IntegrableOn (fun v => |v-t| *k v) (Icc 0 a) :=
  ((ContinuousOn.mul (by fun_prop) m.1).integrableOn_Icc)

lemma moment_shift (M : Dominates F k) (k₀ : (∫ v in Icc 0 a, k v) ≤ K)
    (m₀ : (∫ v in Icc 0 a, |v-c| *k v) ≤ m) (t : ℝ) :
    (∫ v in Icc 0 a, |v-t| *k v) ≤ |t-c| *K+m := by
  have i := M.1.integrableOn_Icc (μ:=volume)
  have j := moment_int M c
  apply le_trans (b:=∫ v in Icc 0 a, |t-c| *k v + |v-c| *k v)
  · apply setIntegral_mono_on (moment_int M t) ((i.const_mul _).add j) measurableSet_Icc
    intro v hv
    simp only [Pi.add_apply]
    rw [← add_mul,add_comm |t-c|,abs_sub_comm t]
    exact mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (M.nonneg hv)
  rw [integral_add (i.const_mul _) j,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left k₀ (abs_nonneg _)) m₀

end Layout

end
end CoulombR3.Section3.Coordinates

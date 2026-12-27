import CoulombR3.Section3.CoordinatesResponse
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

variable (quiet : L.Silent ha A p q) (d : Dynamic A) (b : L.Bound ha A X)
    (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0)
    (hr : |r| ≤ 1) (ok : (L.matrix ha (stage A (boost (pair p q F)) r)).det ≠ 0)
    (y : L.Bound ha (stage A (boost (pair p q F)) r) Y)
    (M : Dominates F k) (k₀ : (∫ v in Icc 0 a, k v) ≤ K)
    (m₀ : (∫ v in Icc 0 a, |v-c| * k v) ≤ m)
include quiet d b fit reg hr ok y M k₀ m₀

theorem ordinary_bill (mk : 0 ≤ m) :
    L.Cost ha (stage A (boost (pair p q F)) r) (pair p q F) (4*X*K) (32*X*K*m) Y := by
  let g := pair p q F
  let D := stage A (boost g) r
  let E := fun t => 16*X*Y*(K*(|t-c| * k t)+m*k t)
  have v {u t : ℝ} := ordinary_point (u:=u) (t:=t) quiet d b fit reg hr ok y M k₀ m₀
  have ik := M.1.integrableOn_Icc (μ:=volume)
  have im := moment_int M c
  have ie : IntegrableOn E (Icc 0 a) := ((im.const_mul K).add (ik.const_mul m)).const_mul _
  have e0 : (∫ t in Icc 0 a, E t) ≤ 32*X*K*m*Y := by
    have K0 := (setIntegral_nonneg measurableSet_Icc (fun _ h => M.nonneg h)).trans k₀
    unfold E
    rw [integral_const_mul,integral_add (im.const_mul K) (ik.const_mul m),
      integral_const_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left m₀ K0)
      (mul_le_mul_of_nonneg_left k₀ mk)) (by positivity [b.1,y.1])).trans_eq (by ring)
  refine ⟨?_,E,ie,e0,?_⟩
  · intro u hu i x hx
    have iz : IntegrableOn (L.column ha D u i x) (Icc 0 a) := L.green_int_time ha D u (fire i x)
    apply le_trans (b:=∫ t in Icc 0 a, 4*X*k t+E t)
    · apply integral_mono_ae (mass_int ha g iz) ((ik.const_mul _).add ie)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h := (b.constant p q) u hu i x hx t ht
      rw [mul_one] at h
      have r := v hu ht i hx h
      apply (pair_sum_le p q F (projIcc 0 a ha t) (fun _ => L.column ha D u i x t)
        (fun _ => r)).trans_eq
      simp only [Pi.add_apply,E]; ring
    rw [integral_add (ik.const_mul _) ie,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left k₀ (by positivity [b.1])) e0
  intro t ht x hx
  have h (i : V) (hi : i = p ∨ i = q) := v ht (Ioo_subset_Icc_self ht.1) i (hx i)
    (show ‖sep p q (L.column ha A t i (x i) t)‖ ≤ 0 by rw [quiet _ ht _ hi,norm_zero])
  exact (pair_sum p q F (projIcc 0 a ha t) (fun i => L.column ha D t i (x i) t)).trans
    ((add_le_add (h p (.inl rfl)) (h q (.inr rfl))).trans_eq (by unfold E; ring))

end Layout

end
end CoulombR3.Section3.Coordinates

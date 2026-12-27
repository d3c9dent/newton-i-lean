import NewtonI.Probe.Threshold
import NewtonI.Probe.Variation

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
noncomputable section
set_option maxHeartbeats 950000

open Net
open scoped Classical
set_option maxRecDepth 3900

open Pair Physical Physical.Prefix Occupation Particles
namespace Net.Selection
variable {A : Cover.Family} {k K : ℕ} (D : Selection A k) {u t R : ℝ} {i j : Fin k}

lemma floor_small (h : D.R.N^(-(1/2:ℝ)) ≤ R) : D.R.Umin ≤ Real.sqrt R := by
  apply le_trans _ (Real.sqrt_le_sqrt h)
  change D.R.N^((-1:ℝ)/3)*D.R.N^(10*D.R.L.lam) ≤ _
  rw [← Real.rpow_add D.R.nn,Real.sqrt_eq_rpow,← Real.rpow_mul D.R.nn.le]
  apply Real.rpow_le_rpow_of_exponent_le D.R.one
  have hh := D.R.L.hlam_lt
  norm_num at hh
  linarith

theorem shell_duration (s : D.R.Stopped) (l : D.R.light) (hu : u ∈ D.P.J)
    (i : Fin k) (hn : 256 ≤ A.n) (hR : D.R.N^(-(1/2:ℝ)) ≤ R)
    (hc : Curve.fastCost D.R.q.K ≤ probeCap K)
    (z : PhasePoint) (Q p : ℝ) (hQ : 2*Real.sqrt R < Q) (hp : R/(2*Q) ≤ p) :
    volume (Icc 0 u ∩
        {t : ℝ | Q / 2 < probeB R (D.V i) (fun v => (A.D.B.Φ v z).2) t ∧
          probeB R (D.V i) (fun v => (A.D.B.Φ v z).2) t ≤ Q} ∩
        {t : ℝ | probeR (D.X i) (fun v => (A.D.B.Φ v z).1) t ≤ p}) ≤
      ENNReal.ofReal (probeCap K * p / Q) := by
  have hR₀ := (Real.rpow_pos_of_pos D.R.nn _).trans_le hR
  have hq : 0 < Q := by linarith [Real.sqrt_nonneg R]
  have hp₀ : 0 ≤ p := le_trans (by positivity) hp
  have hU : D.R.Umin ≤ Q := (D.floor_small hR).trans (by linarith [Real.sqrt_nonneg R])
  have hB : 1 ≤ D.R.N*Q^2*p := by
    have hh := pull_four_le_NmulRsqrt (N:=D.R.N) (by exact_mod_cast hn) hR₀ hR
    have h₁ := mul_le_mul_of_nonneg_left (show Real.sqrt R ≤ Q by
      linarith [Real.sqrt_nonneg R]) (mul_nonneg D.R.nn.le hR₀.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (mul_nonneg D.R.nn.le (sq_nonneg Q)))
    field_simp
    linarith
  let X := particle D.R s l (D.label i)
  let Y := characteristic A D.R.U_pos D.R.q.K z
  apply le_trans _ (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp₀) hq.le))
  apply Curve.fast (X:=X) (Y:=Y) D.R.nn hU hp₀ _ _ _ hB
  · exact fun _ ht => ⟨ht.1.1.1,le_min (D.sub hu ht.1.1).2 (D.P.full (D.sub hu ht.1.1)).2⟩
  · exact fun _ ht => ht.2
  · exact fun _ ht => le_trans (by linarith : Q/6 ≤ Q/2)
      (pull_half_le_norm_of_probeB_gt hQ ht.1.2.1)

/-- Every eligible physical trace meets the analytic probe hypotheses. -/
theorem member (e : Eligible u (R*(Real.log (A.n:ℝ))^2) D) (i : Fin k)
    (hn : 256 ≤ A.n) (hR : D.R.N^(-(1/2:ℝ)) ≤ R) (hk : k ≤ K)
    (hc : Curve.fastCost D.R.q.K ≤ probeCap K)
    (hx : A.M + D.R.Cvel + 12 ≤ probeCap K)
    (hv : k*A.b^100 + A.D.B.Emax ≤ probeH A.n / Real.sqrt R) :
    IsPullMember A.D.B A.n K R u (D.group e.2.2.1) i := by
  have s := e.1
  have l := e.2.1.1.1
  have hu := e.2.2.1
  refine ⟨hk,D.group_scale hu,rfl,⟨?_,?_,(D.variation s hu i).trans hv,
    D.shell_duration s l hu i hn hR hc⟩,e.2.2.2⟩
  · exact fun _ ht => (D.R.position s l _ (D.sub hu ht)).trans hx
  · intro a ha b hb hab
    apply (D.flight s l i (D.sub hu ha) (D.sub hu hb) hab).trans
    rw [mul_add,mul_comm (b-a)]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [A.mass]) (sub_nonneg.mpr hab))
      (mul_le_mul_of_nonneg_right (by linarith [A.mass,D.R.big_vel]) (inv_nonneg.mpr D.R.nn.le))

end Net.Selection

end
end NewtonI

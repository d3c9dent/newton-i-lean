import NewtonI.Secant.Anchor
import NewtonI.Speed.Travel

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

abbrev invR (e : Edge A.n) (t : ℝ) := ((R.G.path e).r t)⁻¹
abbrev changeR (e : Edge A.n) (t : ℝ) :=
  -inner ℝ (R.P.v e.l e.r t) (coulombK (R.P.y e.l e.r t))

lemma c_invR (e : Edge A.n) : ContinuousOn (R.invR e) R.P.J :=
  (R.G.path e).cr.inv₀ (fun _ h => (R.P.rr e.ne h).ne')

lemma c_changeR (e : Edge A.n) : ContinuousOn (R.changeR e) R.P.J := by
  have hc : ContinuousOn (fun t => coulombK (R.P.y e.l e.r t)) R.P.J :=
    (((R.P.cy _ _).norm.pow 3).inv₀ fun _ h =>
      pow_ne_zero _ (R.P.rr e.ne h).ne').smul (R.P.cy _ _)
  exact ((R.P.cv _ _).inner hc).neg

lemma change_inv (e : Edge A.n) (ht : t ∈ R.P.J) :
    (∫ v in (0:ℝ)..t, R.changeR e v) = R.invR e t - R.invR e 0 :=
  increment (y:=R.invR e) (fun _ h => (Particles.reciprocal (R.P.v e.l e.r)
    (R.P.regular.relative h e.ne).1 (R.P.rr e.ne h)).hasDerivWithinAt) (R.c_changeR e) ht

lemma increment_inv (e : Edge A.n) (hu : u ∈ R.P.J) (ht : t ∈ R.P.J) (h : u ≤ t) :
    (∫ v in Icc u t, R.changeR e v) = R.invR e t - R.invR e u := by
  have hi (x) (hx : x ∈ R.P.J) := ((R.c_changeR e).mono
    (uIcc_subset_Icc R.P.zero hx)).intervalIntegrable (μ:=volume)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    ← intervalIntegral.integral_interval_sub_left (hi t ht) (hi u hu),
    R.change_inv e ht,R.change_inv e hu]
  ring

lemma change_bound (e : Edge A.n) (t : ℝ) :
    R.changeR e t ≤ ‖R.P.v e.l e.r t‖*(R.invR e t)^2 := by
  apply (le_abs_self (R.changeR e t)).trans
  rw [← Real.norm_eq_abs,changeR,norm_neg]
  apply (norm_inner_le_norm _ _).trans
  rw [norm_coulombK,invR,inv_pow]
  exact le_rfl

lemma inv_sq (e : Edge A.n) (t : ℝ) : (R.invR e t)^2 = R.N*(R.G.path e).i t := by
  change _ = R.N*(R.N⁻¹ * (((R.G.path e).r t)^2)⁻¹)
  rw [invR,inv_pow,mul_inv_cancel_left₀ R.nn.ne']

lemma inv_mono (e : Edge A.n) (hu : u ∈ R.P.J) (ht : t ∈ R.P.J) (h : u ≤ t)
    {C : ℝ} (hv : ∀ x ∈ Icc u t, ‖R.P.v e.l e.r x‖ ≤ C) :
    R.invR e t ≤ R.invR e u + C*(R.N*∫ x in Icc u t, (R.G.path e).i x) := by
  rw [← sub_le_iff_le_add',← R.increment_inv e hu ht h]
  have hs : Icc u t ⊆ R.P.J := Icc_subset_Icc hu.1 ht.2
  rw [← integral_const_mul,← integral_const_mul]
  apply setIntegral_mono_on ((R.c_changeR e).integrableOn_Icc.mono_set hs)
    ((((R.G.path e).interval hs (R.G.path e).ci).const_mul _).const_mul _) measurableSet_Icc
  intro x hx
  rw [← R.inv_sq]
  exact (R.change_bound e x).trans (mul_le_mul_of_nonneg_right (hv _ hx) (sq_nonneg _))

lemma speed_all (s : R.Stopped) (l : R.light) (e : Edge A.n) (ht : t ∈ R.P.J) :
    ‖R.P.v e.l e.r t‖ ≤ 2*(R.Cvel+A.b) :=
  (norm_sub_le (R.P.V e.l t) (R.P.V e.r t)).trans
    ((add_le_add (R.speed_b s l _ ht) (R.speed_b s l _ ht)).trans_eq (two_mul _).symm)

lemma rough_inv (s : R.Stopped) (l : R.light) (e : Edge A.n) (ht : t ∈ R.P.J) :
    R.invR e t ≤ (R.G.path e).due (R.G.w e) + 2*(R.Cvel+A.b)*(R.N*(R.G.path e).I) := by
  have hc := R.vel_pos
  have hb := A.bp
  have he := (R.G.extra e).start_le
  rw [div_le_iff₀ (R.G.path e).ZZ,mul_comm] at he
  exact (R.inv_mono e R.P.zero ht ht.1 (fun _ h => R.speed_all s l e (Icc_subset_Icc_right ht.2 h))).trans
    (add_le_add ((R.G.path e).initial_inv he)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((R.G.path e).i_sub (Icc_subset_Icc_right ht.2)) R.nn.le) (by positivity)))

end
end NewtonI.Physical.Trial

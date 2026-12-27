import NewtonI.Dressed.Incident

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {C c B α ξ : ℝ}

lemma external_pair (hb : R.P.tiny e) (ha : e.Adj f) : ¬ R.P.tiny f := by
  intro hf
  obtain ⟨ne,i,hi,hj⟩ := Edge.adj_iff.mp ha
  exact ne (Edge.unique R.init.matching hi hj hb hf)

lemma external_regular (s : R.Stopped) (a : R.repeatSize) (hb : R.P.tiny e) (ha : e.Adj f) :
    R.repetition R f f ≤ R.repeatLimit := by
  have hd := R.external_pair hb ha
  rcases R.lemma_repeat R s s a a rfl hd hd with yes|no
  · exact yes
  have hz : R.G.angle R.L f := ⟨no.1.1,no.2.2.1⟩
  have small := (R.proposition_local s).neighbors f hz e (R.adj.mpr ha.symm)
  have gap : R.L.lamStar < 1/3-5*R.L.nu := by
    have hl := R.L.hlamStar_lt
    norm_num at hl
    linarith [R.L.hnu_lt,R.L.hlamStar_lo]
  exact False.elim ((Real.rpow_lt_rpow_of_exponent_lt R.G.N_one gap).not_ge
    ((R.binary_start hb).trans small))

lemma self_kernel (f : Edge A.n) (t : ℝ) : R.kernel R f f t = 4*(R.G.path f).D t := by
  rw [R.kernel_eq]
  let Y := R.G.path f
  change 2*((Y.r t)⁻¹*(R.N⁻¹*(Y.r t^2)⁻¹)+(Y.r t)⁻¹*(R.N⁻¹*(Y.r t^2)⁻¹)) =
    4*(R.N⁻¹*(Y.r t^3)⁻¹)
  simp only [← inv_pow]
  ring

lemma load_moment (s : R.Stopped) (a : R.repeatSize) (hb : R.P.tiny e) (ha : e.Adj f) :
    ∃ z, (∫ t in (0:ℝ)..R.P.s, |t-z| * R.load e f t) ≤
      (A.b^profilePower A)^2 * R.repeatLimit := by
  obtain ⟨z,_,hz⟩ := R.minimum R f f
  refine ⟨z,?_⟩
  have h := hz.le.trans (R.external_regular s a hb ha)
  change (∫ t in R.commonSet R, |t-z| * R.kernel R f f t) ≤ R.repeatLimit at h
  have hint := R.moment_int R f f z
  have eq : R.commonSet R = R.P.J := by unfold commonSet commonTime;rw [min_self]
  rw [eq] at h hint
  rw [intervalIntegral.integral_of_le R.P.origin,← integral_Icc_eq_integral_Ioc]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [← integral_const_mul]
  refine setIntegral_mono_on
    (((continuousOn_id.sub continuousOn_const).abs.mul (R.load_cont hb f)).integrableOn_Icc)
    (hint.const_mul _) measurableSet_Icc ?_
  intro t ht
  have hh := (R.omega_bounds hb).2 _ (R.P.full ht)
  have hu := (R.G.path f).D_nn ht
  rw [R.self_kernel,load,mul_left_comm ((A.b^profilePower A)^2)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hh.1) hh.2 2)
    (le_mul_of_one_le_left hu (by norm_num : (1:ℝ) ≤ 4)) hu (sq_nonneg _)

end
end NewtonI.Physical.Trial

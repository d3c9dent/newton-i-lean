import NewtonI.Fan.Corrected
import NewtonI.Fan.Size
import CoulombR3.Section2.FanWordGeometry

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net Fan
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

abbrev room := Room R.q.K A.M A.D.B.Emax A.n
abbrev boundary (i : Fin A.n) (u t : ℝ) := R.P.z (fanClamp u t) i

lemma S_root : Pair.scale A.n ≤ Real.sqrt (fanScale R.N) := by
  rw [Pair.scale,Real.sqrt_eq_rpow,fanScale,← Real.rpow_mul R.nn.le]
  exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith [gpos])

lemma b_beta : A.b ≤ R.N^beta0 :=
  R.scale.le.trans (R.ready.fuse.trans (Real.rpow_le_rpow_of_exponent_le R.one R.tiny_exponents.1))

lemma movement (i : Fin A.n) (ht : t ∈ R.P.J) (hu : u ∈ R.P.J) :
    R.P.X i u - R.P.X i t = ∫ v in t..u, R.P.V i v := by
  have hd : ∀ v ∈ R.P.J, HasDerivWithinAt (R.P.X i) (R.P.V i v) R.P.J v :=
    fun _ h => (R.P.regular.dx h i).hasDerivWithinAt
  have hc := R.P.cV i
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((hc.mono (R.sub_I ht)).intervalIntegrable) ((hc.mono (uIcc_subset_Icc ht hu)).intervalIntegrable)
  rw [increment hd hc ht, increment hd hc hu] at h
  rw [← sub_sub_sub_cancel_right (R.P.X i u) (R.P.X i t) (R.P.X i 0),← h,add_sub_cancel_left]

lemma endpoint (s : R.Stopped) (a : R.traceSize) (r : R.room) (i : Fin A.n) (hu : u ∈ R.P.J) :
    Endpoint (R.boundary i u) u (width A.n) (fanScale R.N) := by
  have h₁ := Room.bound r A.mass A.D.B.hEmax A.b1 R.b_beta
  have h₂ : Icc 0 u ⊆ R.P.J := Icc_subset_Icc_right hu.2
  constructor
  · exact (fanClamp_continuous hu.1 ((R.P.cX i).mono h₂)).prodMk
      (fanClamp_continuous hu.1 ((R.P.cV i).mono h₂))
  · intro t ht
    rw [boundary,fanClamp_eq ht]
    exact ⟨(R.position s a.1.1 i (h₂ ht)).trans ((add_le_add (add_le_add le_rfl (R.vel_b a))
      le_rfl).trans h₁.1),(R.speed_b s a.1.1 i (h₂ ht)).trans
      ((add_le_add (R.vel_b a) le_rfl).trans h₁.2.1)⟩
  · intro t ht v hv
    simp only [boundary,fanClamp_eq ht,fanClamp_eq hv]
    apply (R.movement i (h₂ ht) (h₂ hv)).trans
    exact intervalIntegral.integral_congr fun w hw => by rw [fanClamp_eq (uIcc_subset_Icc ht hv hw)]
  · intro Q hQ
    have hp := (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos R.nn _)).trans_le hQ.1
    have hg : R.powerMass ≤ A.b :=
      (Real.rpow_le_rpow_of_exponent_le R.one ((half_le_self R.q.hf.le).trans R.q.shallow)).trans
        R.scale.ge
    have hc := (R.correctedA_le s a i hu).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 28802*(R.q.K:ℝ))) le_rfl).trans h₁.2.2)
    obtain ⟨m,l,w,hm,hl,hw⟩ := fan_corrected_velocity_partition hu.1 hp hQ.2
      (((R.c_correctedA i).mono h₂).intervalIntegrable_of_Icc hu.1)
      (fun _ ht _ hv => R.correctedV_diff i (h₂ ht) (h₂ hv))
      (fun _ ht => R.correctedV_eq i (h₂ ht))
      (fun _ ht => ((R.mask s).smooth i _ (h₂ ht)).trans (R.smooth_S.trans (R.S_root.trans hQ.1))) hc
    refine ⟨m,l,w,hm.trans (div_le_div_of_nonneg_right (by linarith [R.time_one hu]) hp.le),?_,hw⟩
    intro k
    obtain ⟨hh,hp',hw',he⟩ := hl k
    refine ⟨hh,hp',hw',?_⟩
    intro t ht v hv
    simp only [boundary,fanClamp_eq (hh ht),fanClamp_eq (hh hv)]
    exact he _ ht _ hv

end
end NewtonI.Physical.Trial

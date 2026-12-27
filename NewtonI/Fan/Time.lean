import NewtonI.Fan.Record
import NewtonI.Fan.Present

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

lemma omitted : 2*R.N^3*Probe.gap A.n ≤ fanInner R.N := by
  have hh : R.N⁻¹ ≤ fanInner R.N := by
    rw [← Real.rpow_neg_one,fanInner]
    exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith [gpos])
  apply le_trans _ hh
  change 2*R.N^3*(R.N^20)⁻¹ ≤ _
  have hp := R.nn
  field_simp
  have h₁ : 3 ≤ R.N := R.P.sample
  linarith [le_self_pow₀ R.one (by decide : (16:ℕ) ≠ 0)]

def replacement (u C : ℝ) (i : Fin A.n) (z : ℝ → PhasePoint) :=
  ∀ t ∈ Icc 0 u, ‖R.P.z t i-z t‖ ≤ C*fanInner R.N

variable {z z' : ℝ → PhasePoint}
lemma project_time (s : R.Stopped) (a : R.traceSize) (hu : u ∈ R.P.J)
    (hr : R.P.s-u ≤ Probe.gap A.n) (ht : t ∈ R.P.J) (hz : R.replacement u C i z) :
    ‖z (min t u)-R.P.z t i‖ ≤ (C+1)*fanInner R.N := by
  have h : min t u ∈ Icc 0 u := ⟨le_min ht.1 hu.1,min_le_right _ _⟩
  have he : |min t u-t| ≤ Probe.gap A.n := by
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
    rcases le_total t u with hl|hl
    · rw [min_eq_left hl];linarith [hu.2]
    · rw [min_eq_right hl];linarith [ht.2]
  have hc := (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) (pow_nonneg R.nn.le 3))).trans R.omitted
  have hm := R.short_move s a i ht (Icc_subset_Icc_right hu.2 h)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (R.P.z (min t u) i) _).trans
  rw [norm_sub_rev (z _),add_mul,one_mul]
  exact add_le_add (hz _ h) (_root_.max_le (hm.1.trans hc) (hm.2.trans hc))

def resolves (N C : ℝ) :=
  fanInner N ≤ fanScale N/4 ∧ 2*(C+1)*fanInner N ≤ fanScale N/4

theorem edge_hit (s : R.Stopped) (a : R.traceSize) (hu : u ∈ R.P.J)
    (hr : R.P.s-u ≤ Probe.gap A.n) (hc : 0 ≤ C) (h : resolves R.N C)
    (hz : R.replacement u C i z) (hz' : R.replacement u C j z')
    (he : R.N^(-alpha0) ≤ R.w i j) :
    ∃ v ∈ Icc 0 u, fanHitScore (fanScale R.N) (z v) (z' v) < 5*fanScale R.N := by
  obtain ⟨t,ht,hh⟩ := R.present s a he
  let v := min t u
  have h₁ := R.project_time s a hu hr ht hz
  have h₂ := R.project_time s a hu hr ht hz'
  have hx : ‖(z v).1-R.P.X i t‖ ≤ (C+1)*fanInner R.N :=
    (norm_fst_le (z v-R.P.z t i)).trans h₁
  have hy : ‖(z' v).1-R.P.X j t‖ ≤ (C+1)*fanInner R.N :=
    (norm_fst_le (z' v-R.P.z t j)).trans h₂
  have hv : ‖(z v).2-R.P.V i t‖ ≤ (C+1)*fanInner R.N :=
    (norm_snd_le (z v-R.P.z t i)).trans h₁
  have hw : ‖(z' v).2-R.P.V j t‖ ≤ (C+1)*fanInner R.N :=
    (norm_snd_le (z' v-R.P.z t j)).trans h₂
  have hb : 0 < fanScale R.N := Real.rpow_pos_of_pos R.nn _
  have hl := fan_physical_hit_transfer R.one (add_nonneg hc zero_le_one) h.1 h.2 hx hy hv hw hh
  have hs : fanHitScore (fanScale R.N) (z v) (z' v) ≤ 4 * fanScale R.N :=
    (le_div_iff₀ (lt_min zero_lt_one ((Real.sqrt_pos.mpr hb).trans_le (le_max_left _ _)))).mp hl
  exact ⟨v,⟨le_min ht.1 hu.1,min_le_right _ _⟩,by linarith⟩

end
end NewtonI.Physical.Trial

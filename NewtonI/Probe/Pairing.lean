import NewtonI.Probe.Field
import CoulombR3.Section1.ProbeProof

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600


/-- A probe against one characteristic. The two intervals compared below
may have different endpoints. -/
structure Trace (R : ℝ) where
  X : ℝ → R3
  V : ℝ → R3
  Y : ℝ → R3
  U : ℝ → R3
  s : ℝ
  pos : 0 < R
  x : ContinuousOn X (Icc 0 s)
  v : ContinuousOn V (Icc 0 s)
  y : ContinuousOn Y (Icc 0 s)
  u : ContinuousOn U (Icc 0 s)

namespace Trace
variable {R : ℝ} (P : Trace R) {J G : Set ℝ} {t : ℝ}
abbrev dom := Icc 0 P.s
abbrev r := probeR P.X P.Y
abbrev d := probeD R P.V P.U
abbrev K (t : ℝ) := gravity (P.X t-P.Y t)
abbrev B (ν : ℕ) (t : ℝ) := (P.r t^ν)⁻¹
abbrev keep (J : Set ℝ) := J ∩ {t | P.d t ≤ P.r t}
abbrev wide (J : Set ℝ) := J ∩ {t | P.d t/2 ≤ P.r t}
abbrev A (J : Set ℝ) (ν : ℕ) := ∫ t in P.keep J, P.B ν t
abbrev H (J : Set ℝ) (ν : ℕ) := ∫ t in P.wide J, P.B ν t
abbrev F (J : Set ℝ) := ∫ t in P.keep J, P.K t
abbrev hit (J : Set ℝ) (α : ℝ) := ∃ t ∈ J, P.r t ≤ α*P.d t

lemma rad (t : ℝ) : R ≤ P.d t := le_probeD P.pos _ _ _
lemma rr (ht : t ∈ P.keep J) : R ≤ P.r t := (P.rad _).trans ht.2
lemma dom_finite : volume P.dom < ⊤ := measure_Icc_lt_top
lemma wide_rr (ht : t ∈ P.wide J) : R/2 ≤ P.r t :=
  (div_le_div_of_nonneg_right (P.rad t) (by norm_num : (0:ℝ) ≤ 2)).trans ht.2
lemma widen : P.keep J ⊆ P.wide J := by
  intro t ht
  exact ⟨ht.1,le_trans (half_le_self (P.pos.le.trans (P.rad _))) ht.2⟩
lemma rc : ContinuousOn P.r P.dom := continuousOn_probeR P.x P.y
lemma dc : ContinuousOn P.d P.dom := continuousOn_probeD P.pos P.v P.u
lemma compact_keep : IsCompact (P.keep P.dom) :=
  isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le P.dc P.rc) inter_subset_left
lemma compact_wide : IsCompact (P.wide P.dom) :=
  isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le (P.dc.div_const _) P.rc) inter_subset_left
lemma meas_keep (hj : J ⊆ P.dom) (hm : MeasurableSet J) : MeasurableSet (P.keep J) := by
  rw [show P.keep J = J ∩ P.keep P.dom from
    Set.ext fun t => ⟨fun h => ⟨h.1,hj h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩]
  exact hm.inter P.compact_keep.measurableSet
lemma nn (ν : ℕ) (t : ℝ) : 0 ≤ P.B ν t := inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
lemma int_wide (hj : J ⊆ P.dom) (ν : ℕ) : IntegrableOn (P.B ν) (P.wide J) volume := by
  have hc : ContinuousOn (P.B ν) (P.wide P.dom) := by
    apply ContinuousOn.inv₀ ((P.rc.mono inter_subset_left).pow _)
    intro t ht
    exact pow_ne_zero _ ((half_pos P.pos).trans_le (P.wide_rr ht)).ne'
  exact (hc.integrableOn_compact P.compact_wide).mono_set (fun _ h => ⟨hj h.1,h.2⟩)

lemma int_keep (hj : J ⊆ P.dom) (ν : ℕ) : IntegrableOn (P.B ν) (P.keep J) volume :=
  (P.int_wide hj ν).mono_set P.widen

lemma int_K (hj : J ⊆ P.dom) : IntegrableOn P.K (P.keep J) volume := by
  have hc : ContinuousOn P.K (P.keep P.dom) := by
    have hc := (P.x.sub P.y).mono (show P.keep P.dom ⊆ P.dom from inter_subset_left)
    unfold K gravity coulombK
    apply ContinuousOn.neg
    apply ContinuousOn.smul (M:=ℝ) _ hc
    apply ContinuousOn.inv₀ (hc.norm.pow 3)
    intro t ht
    exact pow_ne_zero _ (P.pos.trans_le (P.rr ht)).ne'
  exact (hc.integrableOn_compact P.compact_keep).mono_set (fun _ h => ⟨hj h.1,h.2⟩)

lemma H_nn (J : Set ℝ) (ν : ℕ) : 0 ≤ P.H J ν := integral_nonneg (P.nn ν)
lemma H_mono (hj : J ⊆ G) (hg : G ⊆ P.dom) (ν : ℕ) : P.H J ν ≤ P.H G ν :=
  setIntegral_mono_set (P.int_wide hg ν) (Eventually.of_forall (P.nn ν))
    (Eventually.of_forall (fun _ h => ⟨hj h.1,h.2⟩))
lemma F_le (hj : J ⊆ P.dom) : ‖P.F J‖ ≤ P.H P.dom 2 := by
  have he : (fun t => ‖P.K t‖) = P.B 2 := funext fun _ => norm_gravity _
  apply (norm_integral_le_integral_norm _).trans
  rw [he]
  exact setIntegral_mono_set (P.int_wide Subset.rfl 2) (Eventually.of_forall (P.nn 2))
    (Eventually.of_forall (fun _ h => P.widen ⟨hj h.1,h.2⟩))
end Trace


end
end NewtonI.Probe

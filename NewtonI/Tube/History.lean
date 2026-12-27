import NewtonI.Tube.Model

/-! Histories with continuous acceleration primitives. Variables y,v
are relative and scaled by 1/S. Variables c,a are physical centre
coordinates. The primitive is reset at the chosen first endpoint. -/
open Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Tube
open Binary Linear Pair Transfer
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 8192

structure History where
  y : ℝ → R3
  v : ℝ → R3
  c : ℝ → R3
  a : ℝ → R3
  er : ℝ → R3
  ec : ℝ → R3

namespace History
variable (U V : History)
def rel (u : ℝ) := (U.y u,U.v u)
def cen (u : ℝ) := (U.c u,U.a u)
def state (u : ℝ) := (U.rel u,U.cen u)
def gap (u : ℝ) := ‖U.state u - V.state u‖
def relGap (u : ℝ) := ‖U.rel u - V.rel u‖
def cenGap (u : ℝ) := ‖U.cen u - V.cen u‖

lemma gap_eq (u : ℝ) : U.gap V u = max (U.relGap V u) (U.cenGap V u) := Prod.norm_def _
lemma rel_eq (u : ℝ) : U.relGap V u = max ‖U.y u-V.y u‖ ‖U.v u-V.v u‖ := Prod.norm_def _
lemma cen_eq (u : ℝ) : U.cenGap V u = max ‖U.c u-V.c u‖ ‖U.a u-V.a u‖ := Prod.norm_def _
lemma gap_nn (u : ℝ) : 0 ≤ U.gap V u := norm_nonneg _
lemma rel_nn (u : ℝ) : 0 ≤ U.relGap V u := norm_nonneg _
lemma rel_le (u : ℝ) : U.relGap V u ≤ U.gap V u := norm_fst_le (U.state u - V.state u)
lemma cen_le (u : ℝ) : U.cenGap V u ≤ U.gap V u := norm_snd_le (U.state u - V.state u)
lemma y_le (u : ℝ) : ‖U.y u-V.y u‖ ≤ U.gap V u :=
  le_trans (norm_fst_le (U.rel u - V.rel u)) (U.rel_le V u)
lemma v_le (u : ℝ) : ‖U.v u-V.v u‖ ≤ U.gap V u :=
  le_trans (norm_snd_le (U.rel u - V.rel u)) (U.rel_le V u)
lemma c_le (u : ℝ) : ‖U.c u-V.c u‖ ≤ U.gap V u :=
  le_trans (norm_fst_le (U.cen u - V.cen u)) (U.cen_le V u)
lemma a_le (u : ℝ) : ‖U.a u-V.a u‖ ≤ U.gap V u :=
  le_trans (norm_snd_le (U.cen u - V.cen u)) (U.cen_le V u)
lemma gap_triangle (W : History) (u : ℝ) : U.gap W u ≤ U.gap V u + V.gap W u :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _
lemma gap_symm (u : ℝ) : U.gap V u = V.gap U u := norm_sub_rev _ _
lemma gap_self (u : ℝ) : U.gap U u = 0 := by simp [gap]

def R (D : Setup) (u : ℝ) :=
  acceleration 1 (U.y u) (tide D.B D.S u (U.y u) (U.c u))
def J (D : Setup) (u : ℝ) := meanField D.B D.S u (U.y u) (U.c u)

end History

structure Solves (D : Setup) (U : History) (s t e : ℝ) : Prop where
  start : s ∈ Icc 0 D.B.T
  finish : t ∈ Icc 0 D.B.T
  er : U.er s = 0
  ec : U.ec s = 0
  cr : ContinuousOn U.er (uIcc s t)
  cc : ContinuousOn U.ec (uIcc s t)
  be : ∀ u ∈ uIcc s t, ‖U.er u‖ ≤ 2*(e/D.S)
  bc : ∀ u ∈ uIcc s t, ‖U.ec u‖ ≤ e
  dy : ∀ u ∈ uIcc s t, HasDerivWithinAt U.y (U.v u) (uIcc s t) u
  dc : ∀ u ∈ uIcc s t, HasDerivWithinAt U.c (U.a u) (uIcc s t) u
  dv : ∀ u ∈ uIcc s t, HasDerivWithinAt (fun v => U.v v-U.er v) (U.R D u) (uIcc s t) u
  da : ∀ u ∈ uIcc s t, HasDerivWithinAt (fun v => U.a v-U.ec v) (U.J D u) (uIcc s t) u

namespace Solves
variable {D : Setup} {U V : History} {s t e e' u : ℝ} (h : Solves D U s t e)
include h
lemma nn : 0 ≤ e := (norm_nonneg _).trans (h.bc _ left_mem_uIcc)
lemma within (hu : u ∈ uIcc s t) : u ∈ Icc 0 D.B.T :=
  uIcc_subset_Icc h.start h.finish hu

lemma restrict (hu : u ∈ uIcc s t) : Solves D U s u e := by
  have h₀ := uIcc_subset_uIcc_left hu
  exact ⟨h.start,h.within hu,h.er,h.ec,h.cr.mono h₀,h.cc.mono h₀,
    fun v hv => h.be v (h₀ hv),fun v hv => h.bc v (h₀ hv),
    fun v hv => (h.dy v (h₀ hv)).mono h₀,fun v hv => (h.dc v (h₀ hv)).mono h₀,
    fun v hv => (h.dv v (h₀ hv)).mono h₀,fun v hv => (h.da v (h₀ hv)).mono h₀⟩

lemma cy : ContinuousOn U.y (uIcc s t) := fun _ hu => (h.dy _ hu).continuousWithinAt
lemma centre : ContinuousOn U.c (uIcc s t) := fun _ hu => (h.dc _ hu).continuousWithinAt
lemma cv : ContinuousOn U.v (uIcc s t) := by
  have hc : ContinuousOn (fun u => U.v u-U.er u) (uIcc s t) :=
    fun _ hu => (h.dv _ hu).continuousWithinAt
  exact (hc.add h.cr).congr (fun _ _ => (sub_add_cancel _ _).symm)
lemma ca : ContinuousOn U.a (uIcc s t) := by
  have hc : ContinuousOn (fun u => U.a u-U.ec u) (uIcc s t) :=
    fun _ hu => (h.da _ hu).continuousWithinAt
  exact (hc.add h.cc).congr (fun _ _ => (sub_add_cancel _ _).symm)
lemma state : ContinuousOn U.state (uIcc s t) :=
  (h.cy.prodMk h.cv).prodMk (h.centre.prodMk h.ca)
lemma gap (h' : Solves D V s t e') : ContinuousOn (U.gap V) (uIcc s t) :=
  (h.state.sub h'.state).norm

lemma field {p : ℝ → R3} (hp : ContinuousOn p (uIcc s t)) :
    ContinuousOn (fun u => D.B.E u (p u)) (uIcc s t) :=
  D.B.hE_cont.comp (continuousOn_id.prodMk hp) (fun _ hu => ⟨h.within hu,trivial⟩)
lemma cJ : ContinuousOn (U.J D) (uIcc s t) :=
  ((h.field (h.centre.add (h.cy.const_smul (D.S/2)))).add
    (h.field (h.centre.sub (h.cy.const_smul (D.S/2))))).const_smul (1/2:ℝ)
lemma cR (hr : ∀ u ∈ uIcc s t, 0 < ‖U.y u‖) : ContinuousOn (U.R D) (uIcc s t) := by
  have hf := ((h.field (h.centre.add (h.cy.const_smul (D.S/2)))).sub
    (h.field (h.centre.sub (h.cy.const_smul (D.S/2))))).const_smul D.S⁻¹
  have hk : ContinuousOn (fun u => coulombK (U.y u)) (uIcc s t) :=
    ((h.cy.norm.pow 3).inv₀ (fun _ hu => pow_ne_zero _ (hr _ hu).ne')).smul h.cy
  exact (hk.const_smul (-(2*1):ℝ)).add hf

end Solves
end
end NewtonI.Tube

import NewtonI.Probe.Averages

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600


/-- Each label of each restricted history gives one such path. -/
structure Path (B : NewtonBackground) (R : ℝ) where
  X : ℝ → R3
  V : ℝ → R3
  s : ℝ
  length : s ≤ B.T
  pos : 0 < R
  x : ContinuousOn X (Icc 0 s)
  v : ContinuousOn V (Icc 0 s)

variable {B : NewtonBackground} {N : ℕ} {R C D : ℝ}

def bound (B : NewtonBackground) (C D : ℝ) :=
  41*C+3+2*D*C+B.L0+2*B.Emax

lemma capacity (B : NewtonBackground) (c : 0 ≤ C) (d : 0 ≤ D) :
    8*C+1 ≤ bound B C D := by
  unfold bound
  linarith [B.hL0,B.hEmax,mul_nonneg d c]
namespace Path
variable (P Q : Path B R) {Ω : Type*} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
    (ω : Ω) {J G H : Set ℝ} {e : ℝ}
abbrev dom := Icc 0 P.s
abbrev E (t : ℝ) := B.E t (P.X t)
abbrev integral (J : Set ℝ) := ∫ t in J, P.E t

def trace (j : Fin N) : Trace R where
  X := P.X
  V := P.V
  Y t := S.Y j t ω
  U t := S.U j t ω
  s := P.s
  pos := P.pos
  x := P.x
  v := P.v
  y := (S.continuousOn_Y j ω).mono (Icc_subset_Icc_right P.length)
  u := (S.continuousOn_U j ω).mono (Icc_subset_Icc_right P.length)

abbrev single (D : ℝ) := probeSingleBounds P.X P.V (fun j t => S.Y j t ω) (fun j t => S.U j t ω)
  R P.s D
abbrev grid (C : ℝ) (G : Set ℝ) := pull_probeIntervalBounds B P.X P.V
  (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R C G

def result (C : ℝ) (J : Set ℝ) : Prop :=
  ((count (P.trace S ω) J 10).card:ℝ) ≤ C*N*R^2*probeH N ∧
  (N:ℝ)⁻¹*(∑ j, (P.trace S ω j).A J 2) ≤ C*probeH N ∧
  (N:ℝ)⁻¹*(∑ j, (P.trace S ω j).A J 3) ≤ C*probeLog N*probeH N ∧
  ‖(N:ℝ)⁻¹ • (∑ j, (P.trace S ω j).F J) - P.integral J‖ ≤ C*R*probeLog N*probeH N

lemma iE : IntegrableOn P.E P.dom volume := by
  have hc : ContinuousOn P.E P.dom :=
    B.hE_cont.comp (continuousOn_id.prodMk P.x)
      (fun _ ht => ⟨⟨ht.1,ht.2.trans P.length⟩,mem_univ _⟩)
  exact hc.integrableOn_Icc

lemma compare_field (a : J ⊆ P.dom) (b : G ⊆ Q.dom)
    (w : Trimming J G H e) (hl : 1 ≤ probeLog N) (hn : 1 < N)
    (hr : R ≤ 1) (he : e ≤ R^3*probeH N) (len : volume.real J ≤ probeH N)
    (cl : ∀ t ∈ H, ‖P.X t-Q.X t‖ ≤ R) :
    ‖P.integral J-Q.integral G‖ ≤ (B.L0+2*B.Emax)*R*probeLog N*probeH N := by
  have ht : volume J < ⊤ := (measure_mono a).trans_lt measure_Icc_lt_top
  have ht' : volume G < ⊤ := (measure_mono b).trans_lt measure_Icc_lt_top
  have hh := probeH_pos hn
  have hp := P.pos
  have hb := B.hEmax
  have h₀ := B.hL0
  have le' : e ≤ R*probeH N :=
    he.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hp.le hr (by decide)) hh.le)
  apply le_trans (b:=B.L0*R*probeH N+2*B.Emax*e)
  · apply trim_both w.hm w.hj w.hg ht ht' (P.iE.mono_set a) (Q.iE.mono_set b) hb
      (fun t _ => B.hE_bound_global t _) (fun t _ => B.hE_bound_global t _) w.lost w.extra
    apply le_trans (b:=B.L0*R*volume.real H)
    · exact norm_setIntegral_le_of_norm_le_const ((measure_mono w.hj).trans_lt ht)
        (fun t h => (B.hE_lip_global t _ _).trans (mul_le_mul_of_nonneg_left (cl t h) h₀))
    · exact mul_le_mul_of_nonneg_left ((measureReal_mono w.hj ht.ne).trans len) (by positivity)
  · apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left le' (show 0 ≤ 2*B.Emax by positivity))).trans
    linarith only [mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (B.L0+2*B.Emax)*R*probeH N by positivity)]
end Path


end
end NewtonI.Probe

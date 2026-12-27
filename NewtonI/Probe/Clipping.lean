import NewtonI.Probe.Motion
import NewtonI.Probe.Combine
import NewtonI.Probe.Rounding

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600


open Net
variable {B : NewtonBackground} {N : ℕ} {R : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (S : NewtonSample B N Ω)
def Support := {ω | ∀ j, ‖(S.Z j ω).1‖+‖(S.Z j ω).2‖ ≤ B.C0}

lemma support_meas : MeasurableSet (Support S) := by
  unfold Support
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun j =>
    measurableSet_le ((S.hZ_meas j).fst.norm.add (S.hZ_meas j).snd.norm) measurable_const)

lemma char_change {ω : Ω} (ho : ω ∈ Support S)
    (hn : B.C0+B.Emax ≤ (N:ℝ)^3) (j : Fin N)
    {t u : ℝ} (ht : t ∈ Icc 0 B.T) (hu : u ∈ Icc 0 B.T) :
    ‖S.Y j t ω-S.Y j u ω‖ ≤ (N:ℝ)^3*|t-u| ∧ ‖S.U j t ω-S.U j u ω‖ ≤ (N:ℝ)^3*|t-u| := by
  let z := S.Z j ω
  let X (a : ℝ) := (B.Φ a z).1
  let V (a : ℝ) := (B.Φ a z).2
  let F (a : ℝ) := B.E a (X a)
  have hd : ∀ t ∈ Icc 0 B.T, HasDerivWithinAt V (F t) (Icc 0 B.T) t :=
    fun _ h => B.vel_deriv h z
  have hc : ContinuousOn F (Icc 0 B.T) := pull_continuousOn_E_characteristic S j ω
  have hv : ∀ a ∈ Icc (0:ℝ) B.T, ∀ b ∈ Icc (0:ℝ) B.T, ‖V b-V a‖ ≤ B.Emax*|b-a| :=
    fun _ ha _ hb => step_norm ha hb hd hc (fun _ _ => B.hE_bound_global _ _)
  have hh : ∀ x ∈ Icc 0 B.T, ‖V x‖ ≤ (N:ℝ)^3 := by
    intro x hx
    have he := hv 0 ⟨le_rfl,B.hT.le⟩ x hx
    have hz : V 0 = z.2 := congrArg Prod.snd (B.Phi_zero z)
    rw [sub_zero,abs_of_nonneg hx.1,hz] at he
    have h₀ : ‖z.1‖+‖z.2‖ ≤ B.C0 := ho j
    exact (norm_le_norm_sub_add (V x) z.2).trans
      (by linarith only [he,h₀,hn,norm_nonneg z.1,
        mul_le_of_le_one_right B.hEmax (hx.2.trans B.hT_le_one)])
  change ‖X t-X u‖ ≤ _ ∧ ‖V t-V u‖ ≤ _
  exact ⟨step_norm (x:=X) (v:=V) hu ht (fun _ h => B.pos_deriv h z) (B.hΦ_cont_vel z) hh,
    (hv u hu t ht).trans (mul_le_mul_of_nonneg_right (by linarith only [hn,B.hC0]) (abs_nonneg _))⟩

structure Scaled (B : NewtonBackground) (N : ℕ) (R : ℝ) : Prop where
  n : 256 ≤ N
  ok : ProbeScaleOK N R
  log : 1 ≤ probeLog N
  background : B.C0+B.Emax ≤ (N:ℝ)^3
  fine : 2 * gap N ≤ R^3 * probeH N
  last : 3*(N:ℝ)^3 * gap N ≤ R/10

lemma Scaled.size (h : Scaled B N R) : 1 < N := by have := h.n;omega
lemma Scaled.positive (h : Scaled B N R) : 0 < R := h.ok.1
lemma Scaled.one (h : Scaled B N R) : R ≤ 1 := h.ok.2.1.trans (by norm_num)
lemma Scaled.short (h : Scaled B N R) : 2*gap N ≤ probeH N :=
  h.fine.trans (mul_le_of_le_one_left (probeH_pos h.size).le (pow_le_one₀ h.positive.le h.one))

namespace Path
variable {P Q : Path B R} {J G : Set ℝ} {t u : ℝ}
def slow (P : Path B R) (N : ℕ) :=
  ∀ t ∈ P.dom, ∀ u ∈ P.dom, ‖P.X t-P.X u‖ ≤ 2*(N:ℝ)^3*|t-u| ∧
    ‖P.V t-P.V u‖ ≤ 2*(N:ℝ)^3*|t-u|
def near (P Q : Path B R) :=
  ∀ t ∈ Q.dom, ‖P.X t-Q.X t‖ ≤ R/10 ∧ ‖P.V t-Q.V t‖ ≤ Real.sqrt R/8

lemma three (h : Scaled B N R) {x x' x₀ y y' : R3}
    (hx : ‖x-x₀‖ ≤ 2*(N:ℝ)^3*|t-u|) (hy : ‖y-y'‖ ≤ (N:ℝ)^3*|t-u|)
    (hu : |t-u| ≤ gap N) : ‖(x-y)-(x'-y')‖ ≤ R/10+‖x₀-x'‖ := by
  rw [show (x-y)-(x'-y') = (x-x')-(y-y') by abel]
  have he := (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3*(N:ℝ)^3)).trans h.last
  linarith only [he,hx,hy,norm_sub_le (x-x') (y-y'),norm_sub_le_norm_sub_add_norm_sub x x₀ x']

lemma compare {ω : Ω} (ho : ω ∈ Support S) (h : Scaled B N R)
    (s : P.slow N) (c : P.near Q) (j : Fin N)
    (ht : t ∈ P.dom) (hu : u ∈ P.dom) (hq : u ∈ Q.dom) (he : |t-u| ≤ gap N) :
    (P.trace S ω j).Compared (Q.trace S ω j) t u := by
  have h₁ := s _ ht _ hu
  have h₂ := char_change S ho h.background j
    (show t ∈ Icc 0 B.T from ⟨ht.1,ht.2.trans P.length⟩)
    (show u ∈ Icc 0 B.T from ⟨hu.1,hu.2.trans P.length⟩)
  refine ⟨h.one,(three (x':=Q.X u) h h₁.1 h₂.1 he).trans ?_,
    (three (x':=Q.V u) h h₁.2 h₂.2 he).trans ?_⟩
  · linarith [(c _ hq).1]
  · have hr := Real.sqrt_nonneg R
    have hr' : R ≤ Real.sqrt R := by nlinarith [Real.sq_sqrt h.positive.le,h.one,h.positive]
    linarith [(c _ hq).2,h.positive]
end Path


end
end NewtonI.Probe

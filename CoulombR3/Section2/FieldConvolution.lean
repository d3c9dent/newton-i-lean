import CoulombR3.Section2.FieldMajorant
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

variable {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {R C T : ℝ}

structure CompactJet (R C T : ℝ) (g : ℝ → PhasePoint → G) : Prop where
  pos : 0 ≤ C
  cont : ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ)
  bd : ∀ t ∈ Icc 0 T, ∀ z, ‖g t z‖ ≤ C
  supp : ∀ t ∈ Icc 0 T, ∀ z, g t z ≠ 0 → ‖z‖ ≤ R

variable {g : ℝ → PhasePoint → G}
theorem CompactJet.slice (h : CompactJet R C T g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (g t) :=
  h.cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)

theorem CompactJet.next (h : CompactJet R C T g) {d : ℝ → PhasePoint → PhasePoint →L[ℝ] G}
    (hd : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (g t) (d t z) z)
    (hc : ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ z, ‖d t z‖ ≤ C) : CompactJet R C T d := by
  refine ⟨h.pos,hc,hb,?_⟩
  intro t ht z hz
  by_contra! hn
  have he : g t =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hn)] with y hy
    exact by_contra fun ne => (not_le.mpr hy) (h.supp t ht y ne)
  exact hz ((hd t ht z).unique ((hasFDerivAt_const (𝕜 := ℝ) (0:G) z).congr_of_eventuallyEq he))

def incX := ContinuousLinearMap.inl ℝ R3 R3
def restrictK {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : R3 →L[ℝ] G →L[ℝ] E)
    (P : A →L[ℝ] B →L[ℝ] G) : R3 →L[ℝ] A →L[ℝ] B →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ A (B →L[ℝ] G) (B →L[ℝ] E)).flip P).comp
    ((ContinuousLinearMap.compL ℝ B G E).comp L)
def liftK (L : R3 →L[ℝ] G →L[ℝ] E) :
    R3 →L[ℝ] (PhasePoint →L[ℝ] G) →L[ℝ] R3 →L[ℝ] E :=
  let A : (PhasePoint →L[ℝ] G) →L[ℝ] R3 →L[ℝ] G := (ContinuousLinearMap.compL ℝ R3 PhasePoint G).flip incX
  restrictK L A

def term (L : R3 →L[ℝ] G →L[ℝ] E) (g : ℝ → PhasePoint → G) (t : ℝ) (x : R3) (z : PhasePoint) :=
  L (coulombK z.1) (g t (flipAt x z))
def convK (L : R3 →L[ℝ] G →L[ℝ] E) (g : ℝ → PhasePoint → G) (t : ℝ) (x : R3) :=
  ∫ z, term L g t x z

namespace CompactJet
variable (h : CompactJet R C T g) (L : R3 →L[ℝ] G →L[ℝ] E)
include h
theorem meas {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) :
    AEStronglyMeasurable (term L g t x) volume := by
  letI := borel G
  letI := borel E
  haveI : BorelSpace G := ⟨rfl⟩
  haveI : BorelSpace E := ⟨rfl⟩
  exact (show Continuous (fun p : R3 × G => L p.1 p.2) by fun_prop).measurable.comp
    ((km.comp measurable_fst).prodMk ((h.slice ht).measurable.comp (flipAt x).measurable)) |>.aestronglyMeasurable

theorem dom {t : ℝ} (ht : t ∈ Icc 0 T) {x y : R3} (hy : dist y x ≤ 1) (z : PhasePoint) :
    ‖term L g t y z‖ ≤ major R (‖L‖ * C) x z := by
  refine major_dom (mul_nonneg (norm_nonneg L) h.pos) hy z ?_ ?_
  · refine ((L (coulombK z.1)).le_opNorm (g t (flipAt y z))).trans ?_
    rw [mul_right_comm ‖L‖ C]
    exact mul_le_mul (L.le_opNorm _) (h.bd t ht _) (norm_nonneg _) (by positivity)
  · intro hn
    apply h.supp t ht
    intro he
    simp [term,he] at hn

theorem int {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) : Integrable (term L g t x) :=
  (major_int R (‖L‖ * C) x).mono' (h.meas L ht x)
    (Eventually.of_forall (h.dom L ht (by simp : dist x x ≤ 1)))

theorem bound {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) :
    ‖convK L g t x‖ ≤ ‖L‖ * C * ((∫ z, nearK R z) + ∫ z, farK R z) :=
  (norm_integral_le_integral_norm _).trans ((integral_mono (h.int L ht x).norm
    (major_int R (‖L‖ * C) x) (h.dom L ht (by simp : dist x x ≤ 1))).trans_eq (major_eq _ _ x))

theorem joint (L : R3 →L[ℝ] G →L[ℝ] E) :
    ContinuousOn (uncurry (convK L g)) (Icc 0 T ×ˢ univ) := by
  intro p hp
  refine continuousWithinAt_of_dominated (F := fun q : ℝ × R3 => term L g q.1 q.2)
    ?_ ?_ (major_int R (‖L‖ * C) p.2) (Eventually.of_forall ?_)
  · filter_upwards [self_mem_nhdsWithin] with q hq using h.meas L hq.1 _
  · filter_upwards [self_mem_nhdsWithin, continuous_snd.continuousWithinAt.preimage_mem_nhdsWithin
      (ball_mem_nhds p.2 one_pos)] with q hq he using
      Eventually.of_forall (h.dom L hq.1 (le_of_lt (mem_ball.mp he)))
  · intro z
    have hh : Continuous (fun q : ℝ × R3 => (q.1,flipAt q.2 z)) := by
      change Continuous (fun q : ℝ × R3 => (q.1,q.2-z.1,z.2))
      fun_prop
    exact (L (coulombK z.1)).continuous.continuousAt.comp_continuousWithinAt
      ((h.cont.comp (hh.continuousOn (s := Icc 0 T ×ˢ (univ : Set R3))) (fun q hq => ⟨hq.1,mem_univ _⟩)) p hp)

theorem deriv {d : ℝ → PhasePoint → PhasePoint →L[ℝ] G}
    (hd : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (g t) (d t z) z)
    (D : CompactJet R C T d) {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) :
    HasFDerivAt (convK L g t) (convK (liftK L) d t x) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := term L g t)
    (F' := term (liftK L) d t) (ball_mem_nhds x one_pos)
    (Eventually.of_forall (h.meas L ht)) (h.int L ht x) (D.meas _ ht x)
    (Eventually.of_forall fun z y hy => D.dom _ ht (mem_ball.mp hy).le z)
    (major_int R _ x) (Eventually.of_forall ?_)
  intro z y _
  have he : HasFDerivAt (fun w => flipAt w z) incX y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const z.1).prodMk (hasFDerivAt_const _ _)
  exact (L (coulombK z.1)).hasFDerivAt.comp y ((hd t ht _).comp y he)
end CompactJet
end
end CoulombR3.Section2.Background

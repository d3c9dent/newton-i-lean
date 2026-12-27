import NewtonI.VP.JetChain

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
JetField, JetVector, JetExistence. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background

/- JetField -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Jet
variable {C T R L : ℝ} [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

def cap (A : R3 →L[ℝ] X →L[ℝ] Y) (C R : ℝ) := ‖A‖*C*mass R

theorem convolution_bound {g : ℝ → PhasePoint → X} (h : CompactJet R C T g)
    (A : R3 →L[ℝ] X →L[ℝ] Y) {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) :
    ‖convK A g t x‖ ≤ cap A C R :=
  (h.bound A ht x).trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (mul_nonneg (norm_nonneg A) h.pos))

theorem convolution_lip {g : ℝ → PhasePoint → X} (h : CompactJet R C T g)
    (A : R3 →L[ℝ] X →L[ℝ] Y) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hl : ∀ x y, ‖g t x-g t y‖ ≤ C*‖x-y‖) (x y : R3) :
    ‖convK A g t x - convK A g t y‖ ≤ (2*cap A C R)*‖x-y‖ := by
  have hc := h.pos
  let b := ‖A‖*C*‖x-y‖
  have hb : 0 ≤ b := by unfold b; positivity
  have hn (w : R3) (z : PhasePoint) : 0 ≤ major R b w z :=
    major_dom hb (by simp : dist w w ≤ 1) z (by positivity) (fun he => (he rfl).elim)
  unfold convK
  rw [← integral_sub (h.int A ht x) (h.int A ht y)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((h.int A ht x).sub (h.int A ht y)).norm
    ((major_int R b x).add (major_int R b y)) ?_).trans ?_)
  · intro z
    simp only [Pi.sub_apply,Pi.add_apply,term,← map_sub]
    have he : ‖A (coulombK z.1) (g t (flipAt x z) - g t (flipAt y z))‖ ≤ b*‖coulombK z.1‖ := by
      refine (act (A.le_opNorm _) (hl _ _)).trans_eq ?_
      have heq : ‖flipAt x z - flipAt y z‖ = ‖x-y‖ := by
        change ‖((x-z.1,z.2) : PhasePoint) - (y-z.1,z.2)‖ = _
        simp [Prod.norm_def,sub_sub_sub_cancel_right]
      rw [heq]; unfold b; ring
    by_cases hx : g t (flipAt x z) = 0
    · refine le_add_of_nonneg_of_le (hn x z) (major_dom hb (by simp : dist y y ≤ 1) z he ?_)
      intro hh
      exact h.supp t ht _ (fun hy => by simp [hx,hy] at hh)
    exact le_add_of_le_of_nonneg (major_dom hb (by simp : dist x x ≤ 1) z he
      (fun _ => h.supp _ ht _ hx)) (hn y z)
  · simp only [Pi.add_apply]
    rw [integral_add (major_int R b x) (major_int R b y),major_eq,major_eq]
    have h' := mul_le_mul_of_nonneg_left ((le_abs_self ((∫ z, nearK R z) + ∫ z, farK R z)).trans
      (le_add_of_nonneg_right zero_le_one)) hb
    refine (add_le_add h' h').trans_eq ?_
    unfold cap mass b; ring

def fieldC (C R : ℝ) := max 1 (max (cap (liftK attractiveK) C R)
  (max (cap (liftK (liftK attractiveK)) C R) (2*cap (liftK (liftK attractiveK)) C R)))

theorem field {g : ℝ → PhasePoint → ℝ} (h : Box R L T g)
    (hl : L ≤ C) (hj : ∀ r ∈ Icc 0 T, Good C (g r)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Good (fieldC C R) (selfField g t) := by
  obtain ⟨c1,c2⟩ := joints hj h.cont (ht.1.trans ht.2)
  unfold Good at hj
  have a : CompactJet R C T g :=
    ⟨h.pos.trans hl,h.cont,fun s hs z => (h.bd s hs z).trans hl,h.supp⟩
  have b := a.next (fun r hr => (hj r hr).df) c1 (fun r hr => (hj r hr).bd)
  have c := b.next (fun r hr => (hj r hr).dd) c2 (fun r hr => (hj r hr).bb)
  rw [selfField_eq]
  apply good
  refine ⟨le_max_left ..,a.deriv attractiveK (fun r hr => (hj r hr).df) b ht,
    b.deriv _ (fun r hr => (hj r hr).dd) c ht,?_,?_,?_⟩
  · exact fun x => (convolution_bound b _ ht x).trans (le_max_of_le_right (le_max_left ..))
  · exact fun x => (convolution_bound c _ ht x).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))
  · intro x y
    exact (convolution_lip c _ ht (hj t ht).lip x y).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right (le_max_right ..))) (norm_nonneg _))
end Jet
end
end NewtonI.VP.Picard
end

/- JetVector -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Jet
open ContinuousLinearMap
variable {C M R L T : ℝ} [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem linear (A : X →L[ℝ] Y) : Good (max 1 ‖A‖) A := by
  apply good (d := fun _ => A) (b := fun _ => 0)
  refine ⟨le_max_left ..,fun _ => A.hasFDerivAt,fun x => hasFDerivAt_const _ _,
    fun _ => le_max_right ..,fun _ => ?_,fun x y => ?_⟩
  · exact (norm_zero (E := X →L[ℝ] X →L[ℝ] Y)).le.trans (zero_le_one.trans (le_max_left ..))
  · rw [sub_zero]
    exact (norm_zero (E := X →L[ℝ] X →L[ℝ] Y)).le.trans
      (mul_nonneg (zero_le_one.trans (le_max_left ..)) (norm_nonneg _))

theorem plus {f g : X → Y} (hf : Good C f) (hg : Good M g) : Good (C+M) (f+g) := by
  unfold Good at hf hg
  have hp := hf.pos
  have hq := hg.pos
  apply good
  refine ⟨by linarith,fun x => (hf.df x).add (hg.df x),fun x => (hf.dd x).add (hg.dd x),
    fun x => (norm_add_le ..).trans (add_le_add (hf.bd x) (hg.bd x)),
    fun x => (norm_add_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)).trans (add_le_add (hf.bb x) (hg.bb x)),?_⟩
  intro x y
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y)).trans (add_le_add (hf.lip x y) (hg.lip x y))

def vC (C R : ℝ) :=
  max 1 ‖(inl ℝ R3 R3).comp (snd ℝ R3 R3)‖ +
    cost (cost (max 1 ‖fst ℝ R3 R3‖) (fieldC C R)) (max 1 ‖inr ℝ R3 R3‖)

theorem velocity {g : ℝ → PhasePoint → ℝ} (h : Box R L T g)
    (hl : L ≤ C) (hj : ∀ r ∈ Icc 0 T, Good C (g r)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Good (vC C R) (Box.vector g t) := by
  have e : Box.vector g t = ⇑((inl ℝ R3 R3).comp (snd ℝ R3 R3)) +
      (⇑(inr ℝ R3 R3) ∘ selfField g t ∘ ⇑(fst ℝ R3 R3)) := by
    funext z
    simp [Box.vector]
  rw [e]
  exact plus (linear _) (good (compose (good (compose (linear _) (field h hl hj ht))) (linear _)))

theorem cb {g : X → Y} (hs : HasCompactSupport g) (hc : Continuous g) :
    ∃ D, ∀ x, ‖g x‖ ≤ D := by
  obtain ⟨D,d⟩ := (show IsCompact (tsupport g) from hs).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max D 0,fun x => ?_⟩
  by_cases e : g x = 0
  · simp [e]
  exact (d x (subset_closure (show x ∈ support g from e))).trans (le_max_left ..)

theorem compact_lip {g : X → Y} (hs : HasCompactSupport g) (hc : ContDiff ℝ ∞ g) :
    ∃ D, ∀ x y, ‖g x-g y‖ ≤ D*‖x-y‖ := by
  obtain ⟨D,d⟩ := cb (hs.fderiv ℝ) (hc.continuous_fderiv (by simp))
  exact ⟨D,mean (fun x => (hc.differentiable (by simp) x).hasFDerivAt) d⟩

structure Smooth (p : X → Y) : Prop where
  hs : HasCompactSupport p
  hc : ContDiff ℝ ∞ p

theorem Smooth.next {p : X → Y} (h : Smooth p) : Smooth (fderiv ℝ p) :=
  ⟨h.hs.fderiv ℝ,h.hc.fderiv_right (m := ∞) (by simp)⟩
theorem Smooth.bd {p : X → Y} (h : Smooth p) : ∃ B, ∀ x, ‖p x‖ ≤ B :=
  cb h.hs h.hc.continuous
theorem Smooth.lip {p : X → Y} (h : Smooth p) : ∃ B, ∀ x y, ‖p x-p y‖ ≤ B*‖x-y‖ :=
  compact_lip h.hs h.hc
theorem Smooth.diff {p : X → Y} (h : Smooth p) (x : X) : HasFDerivAt p (fderiv ℝ p x) x :=
  (h.hc.differentiable (by simp) x).hasFDerivAt

set_option maxHeartbeats 450000 in
theorem initial {p : X → ℝ} (hs : HasCompactSupport p) (hc : ContDiff ℝ ∞ p) :
    ∃ C, Good C p := by
  have h : Smooth p := ⟨hs,hc⟩
  obtain ⟨A,a⟩ := h.next.bd
  obtain ⟨B,b⟩ := h.next.next.bd
  obtain ⟨D,d⟩ := h.next.next.lip
  unfold Good
  refine ⟨max 1 (max A (max B D)),le_max_left ..,
    h.diff,h.next.diff,
    fun x => (a x).trans (le_max_of_le_right (le_max_left ..)),
    fun x => (b x).trans (le_max_of_le_right (le_max_of_le_right (le_max_left ..))),?_⟩
  exact fun x y => (d x y).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_of_le_right (le_max_right ..))) (norm_nonneg _))
end Jet
end
end NewtonI.VP.Picard
end

/- JetExistence -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open Jet Box
variable {p : PhasePoint → ℝ} {R L T M C : ℝ}

theorem iterates_good (a : Seed p R L) (hk : K R L*T ≤ 1/2) (hp : Good M p)
    (hl : L ≤ C) (hm : M ≤ C) (hc : cost 2 M ≤ C)
    (hw : cost 2 (vC C R)*T ≤ 1) (n : ℕ) :
    ∀ t ∈ Icc 0 T, Good C (iter a hk n t) := by
  induction n with
  | zero => exact fun _ _ => Jet.mono hp hm
  | succ n ih =>
    intro t ht
    let h : Box R L T (iter a hk n) := (a.seq hk n).property
    have hg := flow_good h ht hk hw (fun r hr => velocity h hl ih hr) 0
      ⟨le_rfl,ht.1.trans ht.2⟩
    have eq : iter a hk (n+1) t = p ∘ (fun x => (h.flow ht).atPhase x 0) := by
      funext x
      change p (h.back t x) = _
      rw [h.back_eq ht]; rfl
    rw [eq]
    exact good ((Jet.compose hg hp).mono hc)

theorem local_classical {p : PhasePoint → ℝ} (hs : HasCompactSupport p)
    (hc : ContDiff ℝ ∞ p) (hn : ∀ z, 0 ≤ p z) (hp : IsProbabilityMeasure (phaseDensity p)) :
    ∃ T : ℝ, 0 < T ∧ ∃ P : ClassicalDensity T, P.f 0 = p ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : NewtonData s s, B.f = P.f ∧ B.E = selfField P.f := by
  obtain ⟨M,j⟩ := Jet.initial hs hc
  obtain ⟨R,L,a⟩ := seed_of_smooth hs (hc.of_le (by simp))
  let C := max L (max M (cost 2 M))
  let W := cost 2 (vC C R)
  let T := min ((1/2)/K R L) (1/(|W|+1))
  have hp' := kp R L
  have ht : 0 < T := by unfold T; positivity
  have hk : K R L*T ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ hp').mp (min_le_left ..)
  have hw : W*T ≤ 1 := by
    have h : T*(|W|+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self W) ht.le]
  have H := iterates_good a hk j (C := C) (le_max_left ..) (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..)) hw
  refine ⟨T,ht,classic_of_iterates a hk ht hn hp ?_ (A := C)
    (zero_le_one.trans (a.l.trans (le_max_left ..))) ?_⟩
  · intro n
    obtain ⟨h1,h2⟩ := joints (H n) (a.seq hk n).property.cont ht.le
    unfold Good at H
    exact ⟨fun t he z => ((H n t he).df z).differentiableAt,h1,
      fun t he z => ((H n t he).dd z).differentiableAt,h2⟩
  · unfold Good at H
    exact fun n t he => (H n t he).lip
end
end NewtonI.VP.Picard
end

import NewtonI.VP.ScaledChain

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
ScaledGlue, ScaledExtend, ClassicalContinuation, ClassicalInitial. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background

/- ScaledGlue -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Scaled
open Jet
variable {C M D : ℝ}

open Box
variable {R L T S : ℝ} {g : ℝ → PhasePoint → ℝ} (P : ClassicalDensity T)

def splice (T : ℝ) (f g : ℝ → PhasePoint → ℝ) (r : ℝ) :=
  if r ≤ T then f r else g (r-T)

theorem left {r : ℝ} (h : r ≤ T) : splice T P.f g r = P.f r := if_pos h
theorem right (e : g 0 = P.f T) {r : ℝ} (h : T ≤ r) : splice T P.f g r = g (r-T) := by
  rcases h.eq_or_lt with rfl|hh
  · simp [splice,e]
  exact if_neg (not_le.mpr hh)

theorem splice_cont {A : (PhasePoint → ℝ) → PhasePoint → X}
    (e : g 0 = P.f T)
    (u : ContinuousOn (fun q : ℝ × PhasePoint => A (P.f q.1) q.2) (Icc 0 T ×ˢ univ))
    (v : ContinuousOn (fun q : ℝ × PhasePoint => A (g q.1) q.2) (Icc 0 S ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × PhasePoint => A (splice T P.f g q.1) q.2) (Icc 0 (T+S) ×ˢ univ) := by
  let B := fun q : ℝ × PhasePoint => A (splice T P.f g q.1) q.2
  have hl : ContinuousOn B (Icc 0 T ×ˢ univ) := u.congr fun q h => by
    unfold B; rw [left P h.1.2]
  have hr : ContinuousOn B (Icc T (T+S) ×ˢ univ) := by
    have h : MapsTo (fun q : ℝ × PhasePoint => (q.1-T,q.2)) (Icc T (T+S) ×ˢ univ) (Icc 0 S ×ˢ univ) :=
      fun q hq => ⟨⟨sub_nonneg.mpr hq.1.1,by linarith [hq.1.2]⟩,trivial⟩
    exact (v.comp (by fun_prop) h).congr fun q hq => by
      unfold B; rw [right P e hq.1.1]; rfl
  apply (hl.union_of_isClosed hr (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)).mono
  intro q hq
  rcases le_total q.1 T with h|h
  · exact Or.inl ⟨⟨hq.1.1,h⟩,trivial⟩
  exact Or.inr ⟨⟨h,hq.1.2⟩,trivial⟩

theorem preg : PhaseRegular T P.f := by
  have eq (t) (h : t ∈ Icc 0 T) : fderiv ℝ (P.f t) = P.phaseD t :=
    funext fun x => (P.phaseDeriv t h x).fderiv
  refine ⟨fun t h x => (P.phaseDeriv t h x).differentiableAt,
    P.phaseC.congr (fun q h => (P.phaseDeriv _ h.1 _).fderiv),?_,P.phaseC2.congr ?_⟩
  · intro t h x; rw [eq _ h]; exact (P.phaseDeriv2 _ h x).differentiableAt
  · intro q h; simp only [eq _ h.1]; exact (P.phaseDeriv2 _ h.1 _).fderiv

theorem phase_splice (e : g 0 = P.f T) (a : PhaseRegular S g) :
    PhaseRegular (T+S) (splice T P.f g) := by
  have h := preg P
  refine ⟨?_,splice_cont P (A := fun f => fderiv ℝ f) e h.cont a.cont,?_,
    splice_cont P (A := fun f => fderiv ℝ (fderiv ℝ f)) e h.cont2 a.cont2⟩
  · intro t ht
    rcases le_total t T with k|k
    · rw [left P k]; exact h.diff _ ⟨ht.1,k⟩
    rw [right P e k]; exact a.diff _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩
  · intro t ht
    rcases le_total t T with k|k
    · rw [left P k]; exact h.diff2 _ ⟨ht.1,k⟩
    rw [right P e k]; exact a.diff2 _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩

theorem box_splice (e : g 0 = P.f T) (a : Box R L S g) :
    Box (max P.c₀ R) (max P.cf L) (T+S) (splice T P.f g) := by
  have b : Box P.c₀ P.cf T P.f := by
    have H : Mild (P.f 0) P.c₀ P.cf T P.f := by
      simpa only [show shift P 0 = P.f by funext t; simp [shift] ] using
        shifted P (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
    exact H.toBox
  refine ⟨⟨P.hcf.le.trans (le_max_left ..),splice_cont P (A := id) e P.fc a.cont,?_,?_⟩,?_⟩
  · intro t ht z
    rcases le_total t T with k|k
    · rw [left P k]; exact (b.bd _ ⟨ht.1,k⟩ z).trans (le_max_left ..)
    rw [right P e k]; exact (a.bd _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩ z).trans (le_max_right ..)
  · intro t ht z
    rcases le_total t T with k|k
    · rw [left P k]; exact fun hz => (b.supp _ ⟨ht.1,k⟩ z hz).trans (le_max_left ..)
    rw [right P e k]; exact fun hz => (a.supp _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩ z hz).trans (le_max_right ..)
  · intro t ht x y
    rcases le_total t T with k|k
    · rw [left P k]
      exact (b.lip _ ⟨ht.1,k⟩ x y).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    rw [right P e k]
    exact (a.lip _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩ x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
end Scaled
end
end NewtonI.VP.Picard
end

/- ScaledExtend -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Scaled
open Jet
variable {C M D : ℝ}

open Box
variable {R L T S : ℝ} {g : ℝ → PhasePoint → ℝ}

theorem across {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hac : a ≤ c)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, t ≠ c → HasDerivAt f 0 t) :
    f b = f a := by
  have part (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y)
      (h : y ≤ c ∨ c ≤ x) : f y = f x := by
    rcases hxy.eq_or_lt with e|l
    · rw [e]
    have dd (t : ℝ) (ht : t ∈ Ioo x y) : HasDerivAt f 0 t :=
      hd t ⟨hx.trans_lt ht.1,ht.2.trans_le hy⟩ (by rcases h with h|h <;> linarith [ht.1,ht.2])
    obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) l (hc.mono (Icc_subset_Icc hx hy)) dd
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_pos.mpr l).ne')
  rcases le_total b c with h|h
  · exact part a b le_rfl le_rfl hab (.inl h)
  exact (part c b hac le_rfl h (.inr le_rfl)).trans (part a c le_rfl h hac (.inl le_rfl))

theorem glue (P : ClassicalDensity T) (ht : 0 ≤ T) (hs : 0 < S)
    (h : Mild (P.f T) R L S g) (a : PhaseRegular S g) :
    ∃ Q : ClassicalDensity (T+S), ∀ t ∈ Icc 0 T, Q.f t = P.f t := by
  have e := h.initial hs.le
  let F := splice T P.f g
  let B := box_splice P e h.toBox
  have H : Mild (P.f 0) (max P.c₀ R) (max P.cf L) (T+S) F := by
    refine ⟨B,?_⟩
    intro t h' z
    let u := (B.flow h').atPhase z
    let m (r : ℝ) := F r (u r)
    have hu : ContinuousOn u (Icc 0 t) := ((B.flow h').continuousOn z).mono (Icc_subset_Icc_right h'.2)
    have hm : ContinuousOn m (Icc 0 t) :=
      B.cont.comp (continuousOn_id.prodMk hu) (fun r hr => ⟨Icc_subset_Icc_right h'.2 hr,trivial⟩)
    have hd (r) (hr : r ∈ Ioo 0 t) (ne : r ≠ T) : HasDerivAt m 0 r := by
      have hv : HasDerivAt u (vector F r (u r)) r :=
        path_deriv B h' z ⟨hr.1,hr.2.trans_le h'.2⟩
      rcases lt_or_gt_of_ne ne with l|l
      · have hf : F r = P.f r := left P l.le
        have eq : vector F r = vector P.f r := by
          funext y; unfold vector selfField; rw [hf]
        rw [eq] at hv
        have hv' := (P.derivative r ⟨hr.1,l⟩ (u r)).comp_hasDerivAt r
          ((hasDerivAt_id' r).prodMk hv)
        change HasDerivAt (fun s => P.f s (u s))
          (P.df r (u r) (1,(u r).2,selfField P.f r (u r).1)) r at hv'
        rw [P.vlasov r ⟨hr.1,l⟩] at hv'
        apply hv'.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds l] with s hsr
        exact congrFun (left P (g := g) (le_of_lt hsr)) _
      · have hf : F r = g (r-T) := right P e l.le
        have eq : vector F r = vector g (r-T) := by
          funext y; unfold vector selfField; rw [hf]
        rw [eq] at hv
        have hrt : r-T ∈ Ioo 0 S := ⟨sub_pos.mpr l,by linarith [hr.2,h'.2]⟩
        have hg := h.total hrt (d := fun t => fderiv ℝ (g t))
          (fun t hq x => (a.diff t hq x).hasFDerivAt) a.cont (u r)
        have hv' := hg.comp_hasDerivAt r (((hasDerivAt_id' r).sub_const T).prodMk hv)
        have hz : transverse (vector g (r-T) (u r)) (1,vector g (r-T) (u r)) = 0 := by
          simp [transverse]
        simp only [ContinuousLinearMap.comp_apply,hz,map_zero] at hv'
        apply hv'.congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds l] with s hsr
        exact congrFun (right P e (le_of_lt hsr)) _
    have eq := across h'.1 ht hm hd
    have hz : u t = z := (B.flow h').initial h' z
    unfold m at eq
    rw [hz,show F 0 = P.f 0 from left P ht] at eq
    rw [update,B.back_eq h']
    exact eq
  obtain ⟨Q,hQ⟩ := H.classical (by positivity) (P.nonneg 0 ⟨le_rfl,ht⟩) P.prob (phase_splice P e a)
  exact ⟨Q,fun t hq => by rw [hQ]; exact left P hq.2⟩
end Scaled
end
end NewtonI.VP.Picard
end

/- ClassicalContinuation -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Scaled
open Jet
variable {C M D : ℝ}

open Box
variable {T : ℝ} {p : PhasePoint → ℝ}

theorem propagate_endpoint (P : ClassicalDensity T) (ht : 0 ≤ T)
    (h : Good M (P.f 0)) : ∃ B, Good B (P.f T) := by
  let R := 4 * P.c₀
  let L := max 1 (2 * P.cf)
  have hr : P.c₀ ≤ R := by unfold R; linarith [P.hc₀]
  have hl : P.cf ≤ L := by unfold L; linarith [P.hcf,le_max_right (1:ℝ) (2*P.cf)]
  have a (s : ℝ) (hs : s ∈ Icc 0 T) : Seed (P.f s) R L := by
    refine ⟨by unfold R; linarith [P.hc₀],le_max_left ..,P.jet.slice hs,
      fun z => (P.jet.bd s hs z).trans hl,fun z hz => (P.jet.supp s hs z hz).trans
        (by unfold R; linarith),?_⟩
    intro z w
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (P.phaseDeriv s hs y).hasFDerivWithinAt)
      (fun y _ => (P.derivBound s hs y).trans (by unfold L; linarith [le_max_right (1:ℝ) (2*P.cf)]))
      convex_univ (mem_univ w) (mem_univ z)
  let δ := radius R L
  have hp : 0 < δ := positive R L
  have step (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ n*δ → ∃ B, Good B (P.f t) := by
    induction n with
    | zero =>
      intro t ht' k
      rw [le_antisymm (by simpa using k : t ≤ 0) ht'.1]
      exact ⟨M,h⟩
    | succ n ih =>
      intro t ht' k
      rw [Nat.cast_succ] at k
      by_cases he : t ≤ n*δ
      · exact ih _ ht' he
      let s := (n:ℝ)*δ
      have hs : s ∈ Icc 0 T := ⟨by unfold s; positivity,(le_of_not_ge he).trans ht'.2⟩
      obtain ⟨B,b⟩ := ih s hs le_rfl
      have hle : t-s ≤ δ := by unfold s; linarith
      have hh := propagate (a s hs) b (sub_nonneg.mpr (le_of_not_ge he)) hle
        (shifted P hs.1 (by linarith [ht'.2]) hr hl)
      simpa [shift,s] using hh
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact step n T ⟨ht,le_rfl⟩ ((div_lt_iff₀ hp).mp hn).le

theorem uniform_classical_restart (hp : HasCompactSupport p) (hc : ContDiff ℝ ∞ p)
    (S A U : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} (P : ClassicalDensity T), 0 ≤ T → T ≤ U →
      P.f 0 = p → (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ S) →
      (∫ t in (0:ℝ)..T, P.D₀ t) ≤ A →
      ∃ Q : ClassicalDensity (T+δ), ∀ t ∈ Icc 0 T, Q.f t = P.f t := by
  obtain ⟨R,L,_,_,hr⟩ := uniform_restart hp (hc.of_le (by simp)) S A U
  refine ⟨radius R L,positive R L,?_⟩
  intro T P ht hu h0 hs hi
  obtain ⟨a,_⟩ := hr P ht hu h0 hs hi
  obtain ⟨M,hM⟩ := Jet.initial hp hc
  obtain ⟨B,hB⟩ := propagate_endpoint P ht (M := M) (by rwa [h0])
  have hd := positive R L
  obtain ⟨g,H,C,hC⟩ := construct a hB hd.le le_rfl
  obtain ⟨c1,c2⟩ := joints hC H.cont hd.le
  unfold Good at hC
  exact glue P ht hd H ⟨fun t he z => ((hC t he).df z).differentiableAt,c1,
    fun t he z => ((hC t he).dd z).differentiableAt,c2⟩

/-- Every classical prefix of the same initial datum agrees with the
extension, by uniqueness on the overlap. The bounds need only hold along
a cofinal sequence of prefixes. -/
theorem continuation (hp : HasCompactSupport p) (hc : ContDiff ℝ ∞ p) {U S A : ℝ}
    (prefixes : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ T < U ∧ U-ε < T ∧
      ∃ P : ClassicalDensity T, P.f 0 = p ∧
        (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ S) ∧ (∫ t in (0:ℝ)..T, P.D₀ t) ≤ A) :
    ∃ V : ℝ, U < V ∧ ∃ Q : ClassicalDensity V, Q.f 0 = p ∧
      ∀ {T : ℝ} (P : ClassicalDensity T), T ≤ U → P.f 0 = p →
        ∀ t ∈ Icc 0 T, Q.f t = P.f t := by
  obtain ⟨δ,hd,h⟩ := uniform_classical_restart hp hc S A U
  obtain ⟨T,ht,hu,hnear,P,h0,hs,hi⟩ := prefixes δ hd
  obtain ⟨Q,hQ⟩ := h P ht hu.le h0 hs hi
  have e := (hQ 0 ⟨le_rfl,ht⟩).trans h0
  refine ⟨T+δ,by linarith,Q,e,?_⟩
  intro t F htu hF r hr
  exact overlap Q F (e.trans hF.symm) r ⟨hr.1,le_min (by linarith [hr.2]) hr.2⟩
end Scaled
end
end NewtonI.VP.Picard
end

/- ClassicalInitial -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Initial where
  p : PhasePoint → ℝ
  compact : HasCompactSupport p
  smooth : ContDiff ℝ ∞ p
  nn : ∀ z, 0 ≤ p z
  prob : IsProbabilityMeasure (phaseDensity p)

namespace Initial
variable (I : Initial)
theorem exists_data :
    ∃ s : ℝ, 0 < s ∧ ∃ B : NewtonData s s, B.f 0 = I.p ∧ B.E = selfField B.f ∧
      ∃ P : ClassicalDensity s, P.f = B.f ∧ P.f 0 = I.p := by
  obtain ⟨T,_,P,hp,s,hs,hle,B,hf,he⟩ := local_classical I.compact I.smooth I.nn I.prob
  exact ⟨s,hs,B,(congrFun hf 0).trans hp,by rw [he,hf],P.shorten hle,hf.symm,hp⟩

def time := I.exists_data.choose
theorem positive : 0 < I.time := I.exists_data.choose_spec.1
def data : NewtonData I.time I.time := I.exists_data.choose_spec.2.choose
theorem at_zero : I.data.f 0 = I.p := I.exists_data.choose_spec.2.choose_spec.1
def extended := I.data.extended
theorem density {t : ℝ} (ht : t ∈ Icc 0 I.time) :
    I.extended.f t = I.data.f t := I.data.solution.f_eq ht
theorem initial : I.extended.f 0 = I.p := (I.density ⟨le_rfl,I.positive.le⟩).trans I.at_zero
def solution : ClassicalDensity I.time := I.exists_data.choose_spec.2.choose_spec.2.2.choose
theorem solution_initial : I.solution.f 0 = I.p :=
  I.exists_data.choose_spec.2.choose_spec.2.2.choose_spec.2
theorem agree {T : ℝ} (Q : ClassicalDensity T) (h : Q.f 0 = I.p) :
    ∀ t ∈ Icc 0 (min I.time T), I.solution.f t = Q.f t :=
  overlap I.solution Q (I.solution_initial.trans h.symm)
theorem field_budget :
    (∫ t in Icc 0 I.time, (t+I.time)*I.solution.D₀ t) ≤ 1/16 := by
  have he : I.solution.f = I.data.f := I.exists_data.choose_spec.2.choose_spec.2.2.choose_spec.1
  have hh : ∀ t ∈ Icc 0 I.time, I.solution.D₀ t ≤ I.data.D t := by
    intro t ht
    apply ciSup_le
    intro x
    rw [he,← show I.data.E = selfField I.data.f from I.exists_data.choose_spec.2.choose_spec.2.1,
      (I.data.de _ ht x).fderiv]
    exact I.data.bd _ ht x
  have hi : IntegrableOn I.solution.D₀ (Icc 0 I.time) :=
    (sup_integrable I.positive.le I.solution.cj I.solution.bj).congr_fun
      (fun t h => (I.solution.d_eq t h).symm) measurableSet_Icc
  have hc : ContinuousOn (fun t : ℝ => t+I.time) (Icc 0 I.time) := by fun_prop
  exact (setIntegral_mono_on (hi.continuousOn_mul hc isCompact_Icc)
    (I.data.integrable.continuousOn_mul hc isCompact_Icc) measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_left (hh _ ht) (add_nonneg ht.1 I.positive.le))).trans I.data.budget
end Initial
end
end NewtonI.VP.Picard
end

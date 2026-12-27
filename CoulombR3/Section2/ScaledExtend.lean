import CoulombR3.Section2.ScaledGlue
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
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
end CoulombR3.Section2.Background.Picard

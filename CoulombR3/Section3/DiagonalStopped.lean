import CoulombR3.Section3.DiagonalBackward
import CoulombR3.Section3.DiagonalPhysical
open MeasureTheory Set SimpleGraph
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks Exterior
noncomputable section
set_option maxHeartbeats 900000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem physical_stopped {n : ℕ} {P Q : GroupSystem n} {B : ExtendedBackground}
    {p : LocalTestParams} {β γ C A c : ℝ} (hn : 3 ≤ n)
    (hp : Prefix B p β γ C A c P) (hq : Prefix B p β γ C A c Q)
    (u : Sym2 (Fin n) → Slot (min P.t₁ Q.t₁))
    (H : Full n) (F J : Finset (Sym2 (Fin n))) (K cutoff : ℕ) (δ : ℝ)
    (M : Sym2 (Fin n) → ℝ → E →L[ℝ] E) (clock : ℝ → ℝ) (x v : E) (X : ℝ → E)
    {S : ℝ} (hs : 0 ≤ S) (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (init : clock 0 = 0)
    (lip : ∀ t ∈ Icc 0 S, ∀ r ∈ Icc 0 t, |clock t - clock r| ≤ t-r)
    (cont : ContinuousOn X (Icc 0 S))
    (law : ∀ t ∈ Icc 0 S, X t = x + clock t • v +
      ∫ r in Icc 0 t, (clock t - clock r) • ∑ e ∈ J, M e r (X r)) :
    let f := labels hn (prefix_info hp).1
    let g := labels hn (prefix_info hq).1
    let k := fun e => (u e).pull (kernels f g e)
    let stop := stopAt (edges H) F (Set.toFinite H.verts).toFinset K cutoff δ
    (∀ e ∈ J, ∀ r ∈ Icc 0 S, ‖M e r‖ₑ ≤ k e r) →
    ∃ t ∈ Icc 0 S, (∀ r ∈ Icc 0 S, ‖X r‖ ≤ ‖X t‖) ∧
      ‖X t‖ₑ ≤ ⨆ d, bills J stop k (ENNReal.ofReal (1+S)) ‖X t‖ₑ d ∅ t := by
  intro f g k stop ha
  obtain ⟨L,hl,bounded⟩ := physical_bounded hn hp hq
  obtain ⟨t,ht,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) cont.norm
  refine ⟨t,ht,fun r hr => top hr,?_⟩
  have rate : ∀ e ∈ J, ∀ r ∈ Icc 0 S, k e r ≤ ENNReal.ofReal L := by
    intro e _ r _
    by_cases h : r ∈ (u e).times
    · unfold k Slot.pull
      rw [indicator_of_mem h]
      exact bounded e ((u e).clock r) ((u e).valid h)
    simp [k,Slot.pull,h]
  have free : ∀ r ∈ Icc 0 S, ‖x + clock r • v‖ₑ ≤ ENNReal.ofReal (1+S) := by
    intro r hr
    have h := lip r hr 0 (left_mem_Icc.mpr hr.1)
    rw [init,sub_zero,sub_zero] at h
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add hx ((mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans (by rw [mul_one]; exact h.trans hr.2))
  have bound (r) (hr : r ∈ Icc 0 S) : ‖X r‖ₑ ≤ ENNReal.ofReal ‖X t‖ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (top hr)
  simpa only [ofReal_norm] using transfer_sup J stop M (fun t r => clock t - clock r)
    (fun r => x + clock r • v) X k law lip ha free (norm_nonneg (X t)) hl rate bound ∅ t ht

end
end CoulombR3.Section3.Diagonal

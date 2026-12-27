import CoulombR3.Section2.SyncPhysical
open Filter SimpleGraph Set MeasureTheory
open scoped Classical Topology
namespace CoulombR3.Section2.Sync
variable {V : Type} [Fintype V] {D : SimpleGraph V}

def Test (r : ℝ → ℝ → Prop) (D : SimpleGraph V) (q : Sym2 V → ℝ → ℝ)
    (w : Sym2 V → ℝ) (k : ℕ) (a b ε : ℝ) : Prop :=
  ∃ S, loopSet D S ∧ ∃ h : S.Nonempty, r ε (cycleSpan q S h * cycleMinWeight w S h) ∧
   ((S.card ≤ k ∧ ∀ e ∈ S, r b (w e)) ∨
    ∃ H : D.Subgraph, H.Connected ∧ H.edgeSet.ncard ≤ k ∧ 2 ≤ graphNullity H.coe ∧
      (↑S : Set _) ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, r a (w e))

theorem first_safe {q : ℝ → Sym2 V → ℝ → ℝ} {w : ℝ → Sym2 V → ℝ}
    (hq : ∀ e p, Continuous fun t => q t e p) (hw : ∀ e, Continuous fun t => w t e)
    {k : ℕ} {a b ε t : ℝ} (ht : 0 < t)
    (first : ∀ s ∈ Ico 0 t, ¬ Test (· ≤ ·) D (q s) (w s) k a b ε) :
    ¬ Test (· < ·) D (q t) (w t) k a b ε := by
  rintro ⟨S,hs,h,he,hc⟩
  have c : Continuous fun s => cycleSpan (q s) S h * cycleMinWeight (w s) S h :=
    ((Continuous.finset_sup'_apply (f:=fun e s => q s e (3/4)) h (fun e _ => hq e _)).sub
      (Continuous.finset_inf'_apply (f:=fun e s => q s e (1/4)) h (fun e _ => hq e _))).mul
      (Continuous.finset_inf'_apply (f:=fun e s => w s e) h (fun e _ => hw e))
  have ev : ∀ᶠ s in 𝓝[<] t, ε < cycleSpan (q s) S h * cycleMinWeight (w s) S h :=
    (c.continuousAt.eventually (lt_mem_nhds he)).filter_mono nhdsWithin_le_nhds
  have good (u : ℝ) (E : Set (Sym2 V)) (hE : ∀ e ∈ E, u < w t e) :
      ∀ᶠ s in 𝓝[<] t, ∀ e ∈ E, u ≤ w s e := by
    apply (Filter.eventually_all_finite E.toFinite).mpr
    intro e he'
    exact (((hw e).continuousAt.eventually (lt_mem_nhds (hE e he'))).filter_mono
      nhdsWithin_le_nhds).mono fun _ h' => le_of_lt h'
  have pre : ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t := Ico_mem_nhdsLT ht
  rcases hc with ⟨hk,hb⟩ | ⟨H,hH,hn,hr,hh,ha⟩
  · obtain ⟨s,hs',hu,hv⟩ := (pre.and (ev.and (good b ↑S hb))).exists
    exact first s hs' ⟨S,hs,h,hu.le,.inl ⟨hk,hv⟩⟩
  · obtain ⟨s,hs',hu,hv⟩ := (pre.and (ev.and (good a H.edgeSet ha))).exists
    exact first s hs' ⟨S,hs,h,hu.le,.inr ⟨H,hH,hn,hr,hh,hv⟩⟩

theorem lemma_2_10_span (q : Sym2 V → ℝ → ℝ) (hq : ∀ e, Monotone (q e))
    (C : Finset (Sym2 V)) (hc : loopSet D C) :
    let hC : C.Nonempty := Finset.card_pos.mp (by have := loop_card hc; omega)
    ∃ e ∈ C, ∃ f ∈ C, e ≠ f ∧
      ((∀ te ∈ quantileInterval q e (1 / 10) (1 / 5),
        ∀ tf ∈ quantileInterval q f (1 / 2) (3 / 5),
          cycleSpan q C hC / 3 ≤ tf - te) ∨
       (∀ te ∈ quantileInterval q e (4 / 5) (9 / 10),
        ∀ tf ∈ quantileInterval q f (2 / 5) (1 / 2),
          cycleSpan q C hC / 3 ≤ te - tf)) :=
  lemma_2_10_span_edges q hq C (loop_card hc)


lemma span_diam (q : Sym2 V → ℝ → ℝ) (hq : ∀ e, Monotone (q e))
    (C : Finset (Sym2 V)) (h : C.Nonempty) :
    Metric.diam (⋃ e ∈ C, Icc (q e (1/4)) (q e (3/4))) = cycleSpan q C h := by
  let U := ⋃ e ∈ C, Icc (q e (1/4)) (q e (3/4))
  have sub : U ⊆ Icc (cycleLeft q C h) (cycleRight q C h) := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨(Finset.inf'_le (fun i => q i (1/4)) he).trans hx.1,
      hx.2.trans (Finset.le_sup' (fun i => q i (3/4)) he)⟩
  have l : cycleLeft q C h ∈ U := by
    obtain ⟨e,he,eq⟩ := Finset.exists_mem_eq_inf' h (fun i => q i (1/4))
    exact mem_iUnion₂.mpr ⟨e,he,by unfold cycleLeft; rw [eq]; exact left_mem_Icc.mpr (hq e (by norm_num))⟩
  have r : cycleRight q C h ∈ U := by
    obtain ⟨e,he,eq⟩ := Finset.exists_mem_eq_sup' h (fun i => q i (3/4))
    exact mem_iUnion₂.mpr ⟨e,he,by unfold cycleRight; rw [eq]; exact right_mem_Icc.mpr (hq e (by norm_num))⟩
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (cycleSpan_nonneg q hq C h)
    intro x hx y hy
    rw [Real.dist_eq,abs_le]
    unfold cycleSpan
    constructor <;> linarith [(sub hx).1,(sub hx).2,(sub hy).1,(sub hy).2]
  · have d := Metric.dist_le_diam_of_mem (isCompact_Icc.isBounded.subset sub) r l
    rw [Real.dist_eq] at d
    exact (le_abs_self _).trans d

end CoulombR3.Section2.Sync




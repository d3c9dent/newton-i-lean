import NewtonI.Concentration.Bounds

/-! Bounded differences for finite product probabilities. This is
the variance estimate needed at mesh N^(-1/6). -/
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NewtonI.Concentration
noncomputable section
set_option maxHeartbeats 650000
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} {M c : ℝ}

def Change (f : (Fin n → X) → ℝ) (c : ℝ) : Prop :=
  ∀ (i : Fin n) (x y : Fin n → X), (∀ j, j ≠ i → x j = y j) → |f x-f y| ≤ c

theorem variance_change {f : (Fin n → X) → ℝ} (h : Measurable f)
    (hb : ∀ z, |f z| ≤ M) (hc : Change f c) :
    variance f (product μ n) ≤ n*c^2 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    rw [← zero_pow (by decide : 2 ≠ 0) (M₀:=ℝ)]
    exact osc_variance (bounded h hb) fun x y => by rw [Subsingleton.elim x y]; simp
  | succ n ih =>
    let i : Fin (n+1) := 0
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i).symm
    have he : MeasurePreserving e (μ.prod (product μ n)) (product μ (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm _
    have hs (x : X) (y : Fin n → X) (j : Fin n) : e (x,y) (i.succAbove j) = y j := by
      simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_succAbove]
    have hz (x : X) (y : Fin n → X) : e (x,y) i = x := by
      simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same]
    let F := f ∘ e
    have hm : Measurable F := h.comp he.measurable
    have ho (y : Fin n → X) (x x' : X) : |F (x,y)-F (x',y)| ≤ c := by
      apply hc i
      intro j hj
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      rw [hs,hs]
    let G (y : Fin n → X) := ∫ x, F (x,y) ∂μ
    have hg : Measurable G := hm.stronglyMeasurable.integral_prod_left'.measurable
    have hgb (y) : |G y| ≤ M := abs_mean_le μ (fun x => hb (e (x,y)))
    have hgc : Change G c := by
      intro j y y' hyy
      have hi (z : Fin n → X) : Integrable (fun x => F (x,z)) μ :=
        (bounded (hm.comp (measurable_id.prodMk measurable_const))
          (fun x => hb (e (x,z))) (μ:=μ)).integrable (by norm_num)
      refine mean_change (hi y) (hi y') ?_
      intro x
      apply hc (i.succAbove j)
      intro k hk
      rcases i.eq_self_or_eq_succAbove k with rfl|⟨l,rfl⟩
      · rw [hz,hz]
      · rw [hs,hs]
        exact hyy l (fun h' => hk (congrArg _ h'))
    rw [← he.map_eq,variance_map h.aemeasurable he.measurable.aemeasurable]
    apply (split_variance hm (fun z => hb (e z)) ho).trans
    apply (add_le_add (le_refl (c^2)) (ih hg hgb hgc)).trans_eq
    push_cast; ring

end
end NewtonI.Concentration

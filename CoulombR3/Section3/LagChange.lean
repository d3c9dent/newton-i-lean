import CoulombR3.Section3.SpeedRepeatTheorem
import CoulombR3.Section3.LagSpread
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Lag
open Section1 Section2 SimpleGraph TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : ExtendedBackground} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

lemma update_mp {F : (V → X) → X} (mf : Measurable F)
    (slice : ∀ p, MeasurePreserving (fun u => F (update p i u)) (μ i) (μ i)) :
    MeasurePreserving (fun p => update p i (F p)) (Measure.pi μ) (Measure.pi μ) := by
  let g := fun p => update p i (F p)
  have mg : Measurable g := measurable_update'.comp (measurable_id.prodMk mf)
  refine ⟨mg,Measure.ext fun S m => ?_⟩
  have M : Measurable (S.indicator (1 : (V → X) → ℝ≥0∞)) :=
    measurable_one.indicator m
  rw [Measure.map_apply mg m,← lintegral_indicator_one (m.preimage mg),← lintegral_indicator_one m]
  refine lintegral_eq_of_lmarginal_eq {i} (measurable_one.indicator (m.preimage mg)) M ?_
  rw [lmarginal_singleton,lmarginal_singleton]
  funext p
  refine Eq.trans ?_ ((slice p).lintegral_comp (M.comp (measurable_update p (a:=i))))
  apply lintegral_congr
  intro u
  simp only [indicator,mem_preimage,g,update_idem,Pi.one_apply]

def patch (F : (V → X) → V → X) (s : Finset V) (p : V → X) (i : V) :=
  if i ∈ s then F p i else p i

def Branches (pred : V → V) (s : Finset V) :=
  ∀ t : Finset V, t ⊆ s → t.Nonempty → ∃ i ∈ t, pred i ∉ t

/-- Independence is used only for freezing the two incident arguments of a row. -/
theorem triangular {F : (V → X) → V → X} {pred : V → V}
    (mf : Measurable F) (cut : Branches pred s)
    (locality : ∀ i ∈ s, ∀ p q, p i = q i → p (pred i) = q (pred i) → F p i = F q i)
    (slice : ∀ i ∈ s, ∀ p, MeasurePreserving (fun u => F (update p i u) i) (μ i) (μ i))
    (sep : ∀ i ∈ s, ∀ p q, p (pred i) = q (pred i) → F p i = F q i → p i = q i) :
    MeasurePreserving (patch F s) (Measure.pi μ) (Measure.pi μ) ∧ Injective (patch F s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · rw [show patch F ∅ = id from by funext p j; simp [patch]]
      exact ⟨MeasurePreserving.id _,injective_id⟩
    obtain ⟨i,hi,hp⟩ := cut s Finset.Subset.rfl ne
    have sub := Finset.erase_subset i s
    obtain ⟨mp,inj⟩ := ih _ (Finset.erase_ssubset hi) (fun t h => cut t (h.trans sub))
      (fun j m => locality j (sub m)) (fun j m => slice j (sub m)) (fun j m => sep j (sub m))
    let g := fun p => update p i (F p i)
    have e : patch F s = g ∘ patch F (s.erase i) := by
      funext p j
      by_cases r : j = i
      · subst j
        simp only [comp_apply,g,update_self,patch,ite_eq_left hi]
        apply locality i hi
        · simp [patch]
        simp [patch,hp]
      simp [comp_apply,g,r,patch]
    have ginj : Injective g := by
      intro p q h
      have d (j : V) (r : j ≠ i) : p j = q j := by simpa [g,r] using congrFun h j
      funext j
      by_cases r : j = i
      · subst j
        exact sep i hi p q (d _ (fun e => hp (by rw [e];exact hi))) (by simpa [g] using congrFun h i)
      exact d j r
    rw [e]
    exact ⟨(update_mp ((measurable_pi_apply i).comp mf) (slice i hi)).comp mp,ginj.comp inj⟩

end
end CoulombR3.Section3.Lag

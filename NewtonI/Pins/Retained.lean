import NewtonI.Pins.Exact
import NewtonI.Pins.Exceptions

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

open Trial Cover Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open scoped Classical Sym2

lemma bins_ae_tag {A : Cover.Family} (R : Trial A) (e : PairId A.n)
    {hn : 3 ≤ R.N} (l : Fin (blockCount R.N)) :
    {t | Pins.bins (Fin A.n) A.T hn e t = l} =ᵐ[R.eventμ e]
      {t | R.timeTag e t = l} := by
  let ends : Set ℝ :=
    (fun k : ℕ => (k : ℝ) * blockLen A.T R.N) ''
      (Finset.range (blockCount R.N + 1) : Set ℕ)
  let bad := ends ∪ (Icc (-(R.G.path (R.label e)).d) (R.G.path (R.label e)).s)ᶜ
  have hbad : R.eventμ e bad = 0 :=
    measure_union_null (R.ends_null e) (R.event_compl_null e)
  have hword : wordBin A.T hn = wordBin A.T R.P.sample := rfl
  have hdiff : symmDiff {t | wordBin A.T hn t = l}
      {t | R.timeTag e t = l} ⊆ bad := by
    intro t ht
    by_contra hnot
    have hsupp : t ∈ Icc (-(R.G.path (R.label e)).d) (R.G.path (R.label e)).s := by
      by_contra hout
      exact hnot (Or.inr hout)
    have hend : ∀ k ≤ blockCount R.N, t ≠ (k : ℝ) * blockLen A.T R.N := by
      intro k hk heq
      exact hnot (Or.inl ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), heq.symm⟩)
    have hs : (R.G.path (R.label e)).s = R.P.s := rfl
    have heq := bin_eq_tag R (t := t) (by simpa [hs] using hsupp.2) R.P.duration hend
    have hmem : (wordBin A.T hn t = l) ↔ (R.timeTag e t = l) := by
      rw [hword, heq]
      rfl
    rcases ht with ⟨hin, hout⟩ | ⟨hin, hout⟩
    · exact hout (hmem.1 hin)
    · exact hout (hmem.2 hin)
  have hnull : R.eventμ e
      (symmDiff {t | wordBin A.T hn t = l}
        {t | R.timeTag e t = l}) = 0 :=
    measure_mono_null hdiff hbad
  simpa [Pins.bins] using (ae_eq_set).2
    ⟨measure_mono_null (fun _ hx => Or.inl hx) hnull,
      measure_mono_null (fun _ hx => Or.inr hx) hnull⟩

lemma assigned_bins_eq_tag {A : Cover.Family} (R : Trial A)
    {hn : 3 ≤ R.N} (E : PairId A.n → Set ℝ) (X : Chart A) :
    assigned29 R.eventμ (Pins.bins (Fin A.n) A.T hn) E X =
      R.assigned E X := by
  have hstamp (e : PairId A.n) :
      {t | X.1.stamp e = some (Pins.bins (Fin A.n) A.T hn e t)} =ᵐ[R.eventμ e]
        {t | X.1.stamp e = some (R.timeTag e t)} := by
    cases hs : X.1.stamp e with
    | none => simp
    | some l =>
      have hae := bins_ae_tag R e (hn := hn) l
      filter_upwards [hae] with t ht
      constructor
      · intro h
        exact congrArg some (ht.1 (Option.some.inj h).symm).symm
      · intro h
        exact congrArg some (ht.2 (Option.some.inj h).symm).symm
  have hlaw (e : PairId A.n) :
      timeLaw29 (R.eventμ e)
          {t | X.1.stamp e = some (Pins.bins (Fin A.n) A.T hn e t)} =
        timeLaw29 (R.eventμ e) {t | X.1.stamp e = some (R.timeTag e t)} := by
    have hae := hstamp e
    have hmeas : R.eventμ e {t | X.1.stamp e = some (Pins.bins (Fin A.n) A.T hn e t)} =
        R.eventμ e {t | X.1.stamp e = some (R.timeTag e t)} :=
      measure_congr hae
    unfold timeLaw29
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hmeas ▸ h1)).elim
    · exact (h1 (hmeas.symm ▸ h2)).elim
    · unfold ProbabilityTheory.cond
      rw [measure_congr hae, Measure.restrict_congr_set hae]
  have hpi :
      Measure.pi (fun e => timeLaw29 (R.eventμ e)
        {t | X.1.stamp e = some (Pins.bins (Fin A.n) A.T hn e t)}) =
      Measure.pi (fun e => timeLaw29 (R.eventμ e)
        {t | X.1.stamp e = some (R.timeTag e t)}) := by
    congr 1
    funext e
    exact hlaw e
  simp only [assigned29, Trial.assigned]
  exact congrArg (fun μ : Measure (PairId A.n → ℝ) =>
    μ.real (univ.pi fun e => if X.1.stamp e = none then univ else (E e)ᶜ)) hpi

/-- Selection retention, rewritten as a sum over unstamped witnessing graphs
before the `40^k` resampling payment. -/
lemma retains_retained (bg : Background) {err : ℝ} (herr : 0 < err)
    {A : Cover.Family} (R : Trial A) (c B : ℝ)
    (hret : R.Retains (ranks bg err herr) c B (alpha bg) (eps bg err)
      (k1 bg err) (d2 bg))
    (E : PairId A.n → Set ℝ) (hE : ∀ e, MeasurableSet (E e))
    (hmass : ∀ e, (R.eventμ e).real (E e) ≤ R.N ^ (-d2 bg) * R.eventW e)
    (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ)
    (cases : R.Cases (ranks bg err herr) c B (alpha bg) (k1 bg err) D a s)
    (hn : 3 ≤ R.N) :
    selectionZ (R.marked (ranks bg err herr).ν) D (ranks bg err herr).r a
        (R.paperWeight (ranks bg err herr) c B) / 2 ≤
      ∑ H ∈ underlying
          (Witness (ranks bg err herr).K (ranks bg err herr).g
            (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
            (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
            (R.paperWeight (ranks bg err herr) c B) D s),
        outerWeight (R.marked (ranks bg err herr).ν) a
            (R.N ^ (ranks bg err herr).ζ) R.eventW H *
          (timeProduct R.eventμ H).real
            (retained
              (Witness (ranks bg err herr).K (ranks bg err herr).g
                (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
                (eps bg err) c B (R.marked (ranks bg err herr).ν) R.eventW
                (R.paperWeight (ranks bg err herr) c B) D s)
              (Pins.bins (Fin A.n) A.T R.P.sample) E H) := by
  let P := ranks bg err herr
  let Wit : Chart A → Prop :=
    Witness P.K P.g P.r R.N P.δ (alpha bg) (eps bg err) c B
      (R.marked P.ν) R.eventW (R.paperWeight P c B) D s
  have hwit (X : Chart A) :
      Wit X ↔ R.Chosen P c B (alpha bg) (eps bg err) D s X ∧
        0 < R.paperWeight P c B X :=
    witness_iff R P (α := alpha bg) (ε := eps bg err)
  have hlow := hret E hE hmass D a s cases
  let κ := Pins.bins (Fin A.n) A.T hn
  let Wbin := weightP (G := Complete A.n) (R.N ^ P.ζ) c B (Real.log R.N)
    R.eventW (binMass (Complete A.n) R.eventμ κ)
  have hbin : ∀ e ∈ (Complete A.n).edgeSet, ∀ l,
      binMass (Complete A.n) R.eventμ κ e l = R.partW e l := by
    intro e he l
    have hnd : ¬ e.IsDiag := by
      change e ∈ (⊤ : SimpleGraph (Fin A.n)).edgeSet at he
      rwa [SimpleGraph.edgeSet_top] at he
    simp [binMass, he, hnd, κ]
    have hword : wordBin A.T hn = wordBin A.T R.P.sample := rfl
    have hset : {t | wordBin A.T hn t = l} = {t | wordBin A.T R.P.sample t = l} := by
      ext t
      rw [hword]
      rfl
    change (R.eventμ e).real {t | wordBin A.T hn t = l} = R.partW e l
    rw [hset]
    exact R.wordBin_mass e l
  have hW : Wbin = R.paperWeight P c B :=
    costs_same (zero_lt_one.trans_le (R.cap_ge P)) c B (Real.log R.N)
      (fun e _ => (R.event_pos e).le) (fun _ _ => rfl) hbin
  have hsum :
      (∑ X : Chart A, if R.Chosen P c B (alpha bg) (eps bg err) D s X then
          selectionMass (R.marked P.ν) D P.r a (R.paperWeight P c B) X *
            R.assigned E X
        else 0) =
      ∑ X : Chart A, if Wit X then
          selectionMass (R.marked P.ν) D P.r a Wbin X *
            assigned29 R.eventμ κ E X
        else 0 := by
    apply Finset.sum_congr rfl
    intro X _
    by_cases hpos : 0 < R.paperWeight P c B X
    · by_cases hC : R.Chosen P c B (alpha bg) (eps bg err) D s X
      · have hWX : Wit X := (hwit X).2 ⟨hC, hpos⟩
        rw [ite_eq_left hC, ite_eq_left hWX, assigned_bins_eq_tag R (hn := hn) E X, hW]
      · have hWX : ¬ Wit X := fun h => hC ((hwit X).1 h).1
        rw [ite_eq_right hC, ite_eq_right hWX]
    · have h0 : R.paperWeight P c B X = 0 :=
        le_antisymm (le_of_not_gt hpos)
          (weightP_nonneg _ _ _ _ _ _ (fun e l => R.part_nn e l) X)
      have hWX : ¬ Wit X := fun h => hpos ((hwit X).1 h).2
      have hmass0 : selectionMass (R.marked P.ν) D P.r a
          (R.paperWeight P c B) X = 0 := by
        simp [selectionMass, h0]
      rw [ite_eq_right hWX]
      split_ifs <;> simp [hmass0]
  have ha : ∀ g, 0 ≤ a g := by
    intro g
    rcases cases with ⟨i, _, _, _, ha, _⟩ | ⟨_, _, _, _, ha, _⟩
    · subst ha; unfold plain29; split <;> norm_num
    · subst ha; unfold tilt29; positivity
  have hunstamp := sum_unstamped (μ := R.eventμ) (M := R.N ^ P.ζ)
    (c := c) (B := B) (log_pos_of_three_le hn).le
    (R.marked P.ν) D P.r a ha R.eventW
    (bins_meas A.D.B.hT hn) hE Wit (hlow.trans_eq hsum)
  let Good : Chart A → Prop := fun X => Wit X ∧ 0 < Wbin X
  have hGood (X : Chart A) : Good X ↔ Wit X := by
    constructor
    · exact And.left
    · intro hX
      refine ⟨hX, ?_⟩
      simpa [hW] using ((hwit X).1 hX).2
  have hunder : underlying Good = underlying Wit := by
    ext H
    simp only [underlying, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, (hGood X).1 hX, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, (hGood X).2 hX, rfl⟩
  have hretn (H : (Complete A.n).Subgraph) :
      Pins.retained Good κ E H = Pins.retained Wit κ E H := by
    unfold Pins.retained stampFibre
    congr 1
    ext X
    simp [hGood]
  have hsumGood :
      (∑ H ∈ underlying Good,
          outerWeight (R.marked P.ν) a (R.N ^ P.ζ) R.eventW H *
            (timeProduct R.eventμ H).real (Pins.retained Good κ E H)) =
        ∑ H ∈ underlying Wit,
          outerWeight (R.marked P.ν) a (R.N ^ P.ζ) R.eventW H *
            (timeProduct R.eventμ H).real (Pins.retained Wit κ E H) := by
    rw [hunder]
    exact Finset.sum_congr rfl fun H _ => by rw [hretn]
  have hZeq :
      selectionZ (R.marked P.ν) D P.r a Wbin / 2 =
        selectionZ (R.marked P.ν) D P.r a (R.paperWeight P c B) / 2 := by
    rw [hW]
  have hκ : Pins.bins (Fin A.n) A.T hn =
      Pins.bins (Fin A.n) A.T R.P.sample := by
    funext e t
    rfl
  simpa [hκ] using (hZeq ▸ hunstamp).trans_eq hsumGood

end
end NewtonI.Physical

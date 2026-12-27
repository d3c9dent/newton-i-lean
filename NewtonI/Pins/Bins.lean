import NewtonI.Selection.Physical
import CoulombR3.Section3.WordsBlocks

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open CoulombR3.Section3
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A)

lemma event_mass (e : PairId A.n) :
    (R.eventμ e).real univ = R.eventW e := rfl

lemma event_pos_mass (e : PairId A.n) : 0 < (R.eventμ e).real univ := by
  simpa [event_mass] using R.event_pos e

lemma event_null (e : PairId A.n) : NullSingletonClass (R.eventμ e) :=
  (R.G.extra (R.label e)).ω.nonatomic

lemma event_compl_null (e : PairId A.n) :
    R.eventμ e (Icc (-(R.G.path (R.label e)).d) (R.G.path (R.label e)).s)ᶜ = 0 := by
  let D := (R.G.extra (R.label e)).ω
  have hd : 0 < (R.G.path (R.label e)).d := (R.G.path (R.label e)).dd
  have hmeas : MeasurableSet
      (Icc (-(R.G.path (R.label e)).d) (R.G.path (R.label e)).s)ᶜ :=
    measurableSet_Icc.compl
  have happ := D.apply hmeas hd
  have h1 : (Icc (-(R.G.path (R.label e)).d) (R.G.path (R.label e)).s)ᶜ ∩
      Icc (-(R.G.path (R.label e)).d) 0 = ∅ := by
    ext x
    constructor
    · intro hx
      exact (hx.1 ⟨hx.2.1, hx.2.2.trans (R.G.path (R.label e)).origin⟩).elim
    · exact fun hx => hx.elim
  have h2 : (Icc (-(R.G.path (R.label e)).d) (R.G.path (R.label e)).s)ᶜ ∩
      Ioc 0 (R.G.path (R.label e)).s = ∅ := by
    ext x
    constructor
    · intro hx
      exact (hx.1 ⟨(neg_nonpos.2 hd.le).trans hx.2.1.le, hx.2.2⟩).elim
    · exact fun hx => hx.elim
  have hz : D.μ.real
      (Icc (-(R.G.path (R.label e)).d) (R.G.path (R.label e)).s)ᶜ = 0 := by
    rw [happ, h1, h2, measureReal_empty, setIntegral_empty, mul_zero, add_zero]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hz

lemma ends_null (e : PairId A.n) :
    R.eventμ e
      ((fun k : ℕ => (k : ℝ) * blockLen A.T R.N) ''
        (Finset.range (blockCount R.N + 1) : Set ℕ)) = 0 :=
  haveI := event_null R e
  Set.Finite.measure_zero ((Finset.finite_toSet _).image _) _

lemma ceil_eq_floor_succ {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ (⌊x⌋₊ : ℝ)) :
    ⌈x⌉₊ = ⌊x⌋₊ + 1 := by
  apply le_antisymm (Nat.ceil_le_floor_add_one x)
  have hfloor : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx) hne.symm
  have hlt : ⌊x⌋₊ < ⌈x⌉₊ := by
    exact_mod_cast (lt_of_lt_of_le hfloor (Nat.le_ceil x))
  exact Nat.succ_le_of_lt hlt

lemma bin_eq_tag {t : ℝ}
    (hsupp : t ≤ R.P.s) (hT : R.P.s ≤ A.T)
    (hend : ∀ k ≤ blockCount R.N, t ≠ (k : ℝ) * blockLen A.T R.N) :
    wordBin A.T R.P.sample t = tag A.D.B.hT R.P.sample t := by
  have hN : 3 ≤ R.N := R.P.sample
  have hℓ : 0 < blockLen A.T R.N := blockLen_pos A.D.B.hT hN
  by_cases hpos : 0 < t
  · have htI : t ∈ Ioc 0 A.T := ⟨hpos, hsupp.trans hT⟩
    have hx : 0 ≤ t / blockLen A.T R.N := div_nonneg hpos.le hℓ.le
    have hnot : t / blockLen A.T R.N ≠ (⌊t / blockLen A.T R.N⌋₊ : ℝ) := by
      intro heq
      have hk : ⌊t / blockLen A.T R.N⌋₊ ≤ blockCount R.N := by
        have hmul := blockCount_mul_blockLen (T := A.T) hN
        have hle : t / blockLen A.T R.N ≤ blockCount R.N := by
          rw [div_le_iff₀ hℓ, hmul]
          exact hsupp.trans hT
        exact Nat.floor_le_of_le hle
      exact hend _ hk (by
        have : t = (⌊t / blockLen A.T R.N⌋₊ : ℝ) * blockLen A.T R.N := by
          field_simp [hℓ.ne'] at heq
          linarith
        exact this)
    have hfloor : ⌊t / blockLen A.T R.N⌋₊ < blockCount R.N := by
      have hmul := blockCount_mul_blockLen (T := A.T) hN
      have hle : t / blockLen A.T R.N ≤ (blockCount R.N : ℝ) := by
        rw [div_le_iff₀ hℓ, hmul]
        exact hsupp.trans hT
      have hne : t / blockLen A.T R.N ≠ (blockCount R.N : ℝ) := by
        intro heq
        exact hend _ le_rfl (by
          have : t = (blockCount R.N : ℝ) * blockLen A.T R.N := by
            field_simp [hℓ.ne'] at heq
            linarith
          exact this)
      have hlt : t / blockLen A.T R.N < blockCount R.N := lt_of_le_of_ne hle hne
      exact (Nat.floor_lt hx).2 hlt
    have hmin : min ⌊t / blockLen A.T R.N⌋₊ (blockCount R.N - 1) =
        ⌊t / blockLen A.T R.N⌋₊ :=
      min_eq_left (Nat.le_pred_of_lt hfloor)
    have hceil := ceil_eq_floor_succ hx hnot
    apply Fin.ext
    simp only [wordBin, tag, htI, ↓reduceDIte]
    change min ⌊t / blockLen A.T R.N⌋₊ (blockCount R.N - 1) =
      ⌈t / blockLen A.T R.N⌉₊ - 1
    rw [hmin, hceil, Nat.add_sub_cancel]
  · have htag : tag A.D.B.hT R.P.sample t = ⟨0, one_le_blockCount hN⟩ := by
      simp [tag, show t ∉ Ioc 0 A.T from fun h => hpos h.1]
    have hbin : wordBin A.T R.P.sample t = ⟨0, one_le_blockCount hN⟩ := by
      have : ⌊t / blockLen A.T R.N⌋₊ = 0 :=
        Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) hℓ.le)
      have hmin0 : min ⌊t / blockLen A.T R.N⌋₊ (blockCount R.N - 1) = 0 := by
        rw [this]
        exact Nat.min_eq_left (Nat.zero_le _)
      exact Fin.ext hmin0
    exact hbin.trans htag.symm

lemma wordBin_mass (e : PairId A.n) (l : Fin (blockCount R.N)) :
    (R.eventμ e).real {t | wordBin A.T R.P.sample t = l} = R.partW e l := by
  have hae : {t | wordBin A.T R.P.sample t = l} =ᵐ[R.eventμ e]
      {t | R.timeTag e t = l} := by
    let ends : Set ℝ :=
      (fun k : ℕ => (k : ℝ) * blockLen A.T R.N) ''
        (Finset.range (blockCount R.N + 1) : Set ℕ)
    let bad := ends ∪ (Icc (-(R.G.path (R.label e)).d) (R.G.path (R.label e)).s)ᶜ
    have hbad : R.eventμ e bad = 0 :=
      measure_union_null (ends_null R e) (event_compl_null R e)
    have hdiff : symmDiff {t | wordBin A.T R.P.sample t = l}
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
      have hmem : (wordBin A.T R.P.sample t = l) ↔ (R.timeTag e t = l) := by
        simp [timeTag, heq]
      rcases ht with ⟨hin, hout⟩ | ⟨hin, hout⟩
      · exact hout (hmem.1 hin)
      · exact hout (hmem.2 hin)
    have hnull : R.eventμ e
        (symmDiff {t | wordBin A.T R.P.sample t = l}
          {t | R.timeTag e t = l}) = 0 :=
      measure_mono_null hdiff hbad
    exact (ae_eq_set).2
      ⟨measure_mono_null (fun _ hx => Or.inl hx) hnull,
        measure_mono_null (fun _ hx => Or.inr hx) hnull⟩
  exact (measureReal_congr hae).trans (R.part_measure e l)

end
end NewtonI.Physical.Trial

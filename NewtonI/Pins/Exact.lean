import NewtonI.Pins.Bins
import NewtonI.Selection.Extract
import CoulombR3.Section3.PinsExact

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open CoulombR3.Section3 CoulombR3.Section3.Pins
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A)
variable (P : Ranks) {c B α ε : ℝ}

lemma cases_mode {k : ℕ} {D : (Complete A.n).Subgraph} {a s : ℕ → ℝ}
    (h : R.Cases P c B α k D a s) :
    Mode P.K k P.r R.N P.δ α (R.N ^ P.ζ) (R.marked P.ν) R.eventW
      (R.paperWeight P c B) D a s := by
  rcases h with ⟨i, hi, rfl, ht, rfl, rfl⟩ | ⟨hc, hk, hr, hcap, rfl, rfl⟩
  · exact Or.inl ⟨i, hi, rfl, ht, rfl, rfl⟩
  · exact Or.inr ⟨hc, hk, hr, hcap, rfl, rfl⟩

lemma witness_chosen {D : (Complete A.n).Subgraph} {s : ℕ → ℝ}
    {H : Chart A}
    (h : Witness P.K P.g P.r R.N P.δ α ε c B (R.marked P.ν) R.eventW
      (R.paperWeight P c B) D s H) :
    R.Chosen P c B α ε D s H ∧ 0 < R.paperWeight P c B H := by
  rcases h with ⟨hle, hrk, hsz, hext, hcyc, hpos⟩
  exact ⟨⟨hle, hrk, hsz, hext, hcyc⟩, hpos⟩

lemma chosen_witness {D : (Complete A.n).Subgraph} {s : ℕ → ℝ}
    {H : Chart A}
    (hC : R.Chosen P c B α ε D s H)
    (hpos : 0 < R.paperWeight P c B H) :
    Witness P.K P.g P.r R.N P.δ α ε c B (R.marked P.ν) R.eventW
      (R.paperWeight P c B) D s H :=
  ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2, hpos⟩

lemma witness_iff {D : (Complete A.n).Subgraph} {s : ℕ → ℝ}
    {H : Chart A} :
    Witness P.K P.g P.r R.N P.δ α ε c B (R.marked P.ν) R.eventW
        (R.paperWeight P c B) D s H ↔
      R.Chosen P c B α ε D s H ∧ 0 < R.paperWeight P c B H :=
  ⟨witness_chosen R P, fun h => chosen_witness R P h.1 h.2⟩

/-- The Coulomb selection theorem, applied to the Newton event measures.
The bin masses agree with `partW` because the two stamp conventions differ
only on a null set, so the selected weight is exactly `paperWeight`. -/
theorem selection_exact_newton {d : ℝ}
    (ha : P.Tilt α) (he : 0 < ε) (he' : ε < α / 10) (k : ℕ) (hd : 0 < d) :
    ∀ᶠ B : ℝ in atTop, ∃ c₀ : ℝ, 0 < c₀ ∧ selectionCut29 ε ≤ c₀ ∧
      ∀ c : ℝ, 0 < c → c < c₀ →
      ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
      R.rankControl P c B →
      ∀ E : PairId A.n → Set ℝ,
      (∀ e ∈ (Complete A.n).edgeSet, ∀ t ∉ E e, t ≤ A.T) →
      (∀ e, MeasurableSet (E e)) →
      (∀ e ∈ (Complete A.n).edgeSet,
        (R.eventμ e).real (E e) ≤ R.N ^ (-d) * R.eventW e) →
      ∀ (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ),
      R.Cases P c B α k D a s →
      Coverage R.eventμ E A.T R.P.sample B
        (selectionZ (R.marked P.ν) D P.r a (R.paperWeight P c B))
        (R.N ^ P.ζ) R.eventW (R.marked P.ν) a
        (Witness P.K P.g P.r R.N P.δ α ε c B (R.marked P.ν) R.eventW
          (R.paperWeight P c B) D s) := by
  filter_upwards [selection_exact P.hk P.hd P.hu ha.1 he he' k hd ha.2.1 ha.2.2]
    with B pick
  obtain ⟨c₀, hc₀, hcut, hq⟩ := pick
  refine ⟨c₀, hc₀, hcut, ?_⟩
  intro c hc hc'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hq c hc hc'),
    eventually_ge_atTop 3] with n sel hn
  intro A hnA R ctrl E hlim hmeas hrare D a s cases
  subst hnA
  haveI : ∀ e, IsFiniteMeasure (R.eventμ e) := R.event_finite
  have hpos : ∀ e ∈ (Complete A.n).edgeSet, 0 < (R.eventμ e).real univ :=
    fun e _ => R.event_pos_mass e
  have hmass : ∀ e ∈ (Complete A.n).edgeSet,
      (R.eventμ e).real univ = R.eventW e := fun e _ => R.event_mass e
  have hbin : ∀ e ∈ (Complete A.n).edgeSet, ∀ j,
      (R.eventμ e).real {t | bins (Fin A.n) A.T R.P.sample e t = j} =
        R.partW e j := by
    intro e _ j
    simpa [Pins.bins] using R.wordBin_mass e j
  have hrare' : ∀ e ∈ (Complete A.n).edgeSet,
      (R.eventμ e).real (E e) ≤ R.N ^ (-d) * (R.eventμ e).real univ := by
    intro e he
    simpa [event_mass] using hrare e he
  exact sel R.P.sample A.T A.D.B.hT (R.marked P.ν) (R.marked_sub P.ν) P.ζ
    R.eventμ E hlim hmeas hpos hrare' R.eventW R.partW hmass hbin
    ctrl D a s (R.cases_mode P cases)

/-- Both selection alternatives retain at least half of `selectionZ`,
including the seed tilt. The factor `40^k` is the resampling loss of
`Coverage`, and the witnessing stamps remain those of the original list. -/
theorem retains_half {d : ℝ}
    (ha : P.Tilt α) (he : 0 < ε) (he' : ε < α / 10) (k : ℕ) (hd : 0 < d) :
    ∀ᶠ B : ℝ in atTop, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ c : ℝ, 0 < c → c < c₀ →
      ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
      R.rankControl P c B →
      ∀ E : PairId A.n → Set ℝ,
      (∀ e ∈ (Complete A.n).edgeSet, ∀ t ∉ E e, t ≤ A.T) →
      (∀ e, MeasurableSet (E e)) →
      (∀ e ∈ (Complete A.n).edgeSet,
        (R.eventμ e).real (E e) ≤ R.N ^ (-d) * R.eventW e) →
      ∀ (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ),
      R.Cases P c B α k D a s →
      ∀ (M₀ : ℕ) (Q : (Complete A.n).Subgraph → PairId A.n → Set ℝ),
      (∀ H ∈ underlying
          (Witness P.K P.g P.r R.N P.δ α ε c B (R.marked P.ν) R.eventW
            (R.paperWeight P c B) D s),
        Pins.Windows H R.eventμ A.T R.N M₀ E (Q H)) →
      selectionZ (R.marked P.ν) D P.r a (R.paperWeight P c B) / 2 ≤
        ∑ H ∈ underlying
            (Witness P.K P.g P.r R.N P.δ α ε c B (R.marked P.ν) R.eventW
              (R.paperWeight P c B) D s),
          retainedCost (R.marked P.ν) a (R.N ^ P.ζ) R.eventW H *
            (timeProduct R.eventμ H).real
              (admissible H A.T R.P.sample B M₀ E (Q H)) := by
  filter_upwards [selection_exact_newton P ha he he' k hd] with B pick
  obtain ⟨c₀, hc₀, _, hq⟩ := pick
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc hc'
  filter_upwards [hq c hc hc'] with n sel
  intro A hn R ctrl E hlim hmeas hrare D a s cases M₀ Q hwin
  exact sel hn R ctrl E hlim hmeas hrare D a s cases M₀ Q hwin

end
end NewtonI.Physical.Trial

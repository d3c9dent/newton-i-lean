import NewtonI.Diagonal.Moments
import NewtonI.Outside.Mass
import CoulombR3.Section3.DiagonalBags
import CoulombR3.Section3.DiagonalPaper
import CoulombR3.Section3.DiagonalTheorem
import CoulombR3.Section3.DiagonalRates

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
open NewtonI.Append
set_option maxRecDepth 3600
variable {A : Cover.Family} (R : Trial A)
variable {P : Ranks} {H : (Complete A.n).Subgraph}
variable {c B α ε : ℝ}

lemma selected_of (hr : R.rankControl P c B)
    (hw : Witness P.K P.r P.δ R.N (R.N^P.ζ) c B α ε H (R.marked P.ν) R.eventW R.partW)
    (hg : ∀ J : Marks (Fin A.n) (blockCount R.N), J.1.sub = H →
      0 < R.paperWeight P c B J → stampedRank (R.marked P.ν) J.1 < P.g) :
    Selected P.K P.g P.r P.δ α ε P.ζ c B R.N (R.marked P.ν) H R.eventW R.partW := by
  obtain ⟨_, J, hJ, pos, sz, budget⟩ := hw
  exact ⟨hr, J, hJ, pos, hg J hJ pos, sz, budget⟩

lemma bags_from_selected
    (prep : ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
      (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      Selected P.K P.g P.r P.δ α ε P.ζ c B R.N F H w wl →
      let r : Rules U := ⟨H, F, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩
      RangeData r P.r ∧ ∀ (J : Family U) {x y : U}
        {Q : (⊤ : SimpleGraph U).Walk x y},
        Along r J Q → BagBound r J P.r R.N c ε α w)
    (sel : Selected P.K P.g P.r P.δ α ε P.ζ c B R.N (R.marked P.ν) H
      R.eventW R.partW) :
    let r : Rules (Fin A.n) :=
      ⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩
    RangeData r P.r ∧ ∀ (J : Family (Fin A.n)) {x y : Fin A.n}
      {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y},
      Along r J Q → BagBound r J P.r R.N c ε α R.eventW :=
  prep (R.marked P.ν) H R.eventW (fun e => R.event_pos e) R.partW
    R.part_nn R.part_sum sel

/-- Selected bag bounds from `prepare_bags`, specialized to the rank cutoffs of `P`. -/
theorem selected_bags_eventual (P : Ranks) {α ε : ℝ}
    (ha : 0 < α) (he : 0 < ε) (hz : 2 * ε < P.ζ)
    (har : α * (P.r : ℝ) < 1) :
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
      ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
        (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
        (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
        Selected P.K P.g P.r P.δ α ε P.ζ c B N F H w wl →
        let r : Rules U := ⟨H, F, ∅, ⌈c * Real.log N⌉₊, 0, P.K, P.g, P.δ⟩
        RangeData r P.r ∧ ∀ (J : Family U) {x y : U}
          {Q : (⊤ : SimpleGraph U).Walk x y},
          Along r J Q → BagBound r J P.r N c ε α w := by
  simpa [Ranks.g, Ranks.r] using
    prepare_bags (K := P.K) (δ := P.δ) (α := α) (ε := ε) (ζ := P.ζ)
      P.hk P.hd P.hu ha he hz har

end
end NewtonI.Physical.Trial

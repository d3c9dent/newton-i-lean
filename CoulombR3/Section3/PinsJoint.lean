import CoulombR3.Section3.PinsExact
import CoulombR3.Section3.ExternalSelected
import CoulombR3.Section3.PinsBorel
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}


variable {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams}
  {A d M : ℝ} {e : LocalEdge P}

variable {g k b : ℕ} {ν : ℕ → ℝ}
  {F : Finset (Sym2 (Fin n))} {H : Full n}
  {f : Sym2 (Fin n) → LocalEdge P}

abbrev Times (n : ℕ) := Sym2 (Fin n) → ℝ
abbrev Graphs (n : ℕ) := ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin (blockCount n))

def eligible (B : ExtendedBackground) (u : Calibration) (p : LocalTestParams) (A d M : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (hn : 3 ≤ (n:ℝ)) (L : ℝ)
    (g k b : ℕ) (ν : ℕ → ℝ) (r : Request n) : Set (Times n) :=
  admissible H B.T hn L (shifts g k b) (exceptions B u p A d ∘ f)
    (cut B u p A M f H k ν r)

theorem eligible_meas (t : Timetable P B u p A d M) (hn : 3 ≤ (n:ℝ)) (L : ℝ)
    {r : Request n} (v : Valid B u p A f H g k b ν r) :
    MeasurableSet (eligible B u p A d M f H hn L g k b ν r) :=
  admissible_meas H B.hT hn L _ (fun i => exceptions_meas B u p A d (f i) t.h0)
    (fun j hj => restricted_meas B u A M (f j) _ _ _ (fun m => (v.2.2.2 j hj m).1))

theorem pin_bin (t : Timetable P B u p A d M) (hn : 3 ≤ (n:ℝ)) (e : LocalEdge P)
    (l : Fin (blockCount n)) :
    (lawOf B A e).real {x | wordBin B.T hn x = l} = blockList B.T A P e l := by
  have aux : ∀ y : ℝ, P.N = y → ∀ (h : 3 ≤ y) (j : Fin (blockCount y)),
      (lawOf B A e).real {x | wordBin B.T h x = j} =
        P.blockWeight e.left e.right B.T A (j.val+1) := by
    rintro _ rfl h j
    exact actual_bin e t.h0 B.hT t.maxTime B.hTbar t.pos h j
  exact aux _ t.size hn l

def GoodTimes (B : ExtendedBackground) (u : Calibration) (p : LocalTestParams) (A d M : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (hn : 3 ≤ (n:ℝ)) (L ζ Z : ℝ)
    (g : ℕ) (ν : ℕ → ℝ) (a : ℕ → ℝ) (Y : Graphs n → Prop) :=
  (∀ H ∈ underlying Y, ∃ i ≤ g, Gap H (fun j => (f j).initialScale) P.N ν i) ∧
  ∀ (k b : ℕ) (R : Full n → Request n),
    (∀ H ∈ underlying Y, Valid B u p A f H g k b ν (R H)) →
    let E := fun H => eligible B u p A d M f H hn L g k b ν (R H)
    (∀ H ∈ underlying Y, MeasurableSet (E H)) ∧
    Z/2 ≤ ∑ H ∈ underlying Y,
      retainedCost (actualF f ν) a ((n:ℝ)^ζ) (total B A f) H *
      (timeProduct (lawOf B A ∘ f) H).real (E H)

theorem paid_times (t : Timetable P B u p A d M) (hn : 3 ≤ (n:ℝ)) (s : Slots g ν d)
    {Y : Graphs n → Prop} (rk : ∀ X, Y X → stampedRank (actualF f ν) X.1 < g)
    {L ζ Z : ℝ} {a : ℕ → ℝ}
    (c : Coverage (lawOf B A ∘ f) (exceptions B u p A d ∘ f) B.T hn L Z
      ((n:ℝ)^ζ) (total B A f) (actualF f ν) a Y) :
    GoodTimes B u p A d M f hn L ζ Z g ν a Y := by
  constructor
  · intro H h
    obtain ⟨X,q,rfl⟩ := (underlying_iff Y H).mp h
    exact choose_gap X (rk X q) s (by linarith [t.large])
  intro k b R v E
  refine ⟨fun H h => eligible_meas t hn L (v H h),?_⟩
  apply c (shifts g k b) (fun H => cut B u p A M f H k ν (R H))
  intro H h
  obtain ⟨X,q,rfl⟩ := (underlying_iff Y H).mp h
  exact pay_windows t s X (rk X q) (v _ h)


end
end CoulombR3.Section3.Pins

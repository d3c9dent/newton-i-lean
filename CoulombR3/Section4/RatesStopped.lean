import CoulombR3.Section3.JoinedCycles
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section4.Rates
open Section1 Section2 Section2.Sync Section2.Particles Section3
open Section3.Diagonal Section3.Orbit Section3.Coordinates
open Section3.FirstEquality Section3.Specification Section3.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : ExtendedBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size

/-- Parameters to be chosen once, before the sample size. The exponents
ε and τ are respectively the selection and the desired error exponents. -/
structure Setup (B : ExtendedBackground) (τ : ℝ) where
  r : Coordinates.Range
  M₀ : ℕ
  r₀ : ℕ
  b₀ : ℝ
  k : ℕ
  ε : ℝ
  η : ℝ
  θ : ℝ
  d : ℝ
  D : ℝ
  base : FirstEquality.Parameters r r₀ M₀
  cap : 200 ≤ r.K
  delta : r.δ' ≤ r.p.deltaStar
  slim : r.p.lamStar < mu₁/10^6
  rate : r.δ < τ
  fine : 4*r.γ < τ
  gaps : Gaps r
  reach : r.α < 1/10^7*((r.g:ℝ)+1)^(-4:ℤ)
  test : r.Tests b₀ k
  indices : ∀ i ≤ r.g, ∀ j < r.J, Indices r b₀ θ k i j
  numbers : Numbers r θ η
  small : 100*θ ≤ r.base.nu
  room : Specification.Room r ε θ
  ep : r.Tiny ε
  et : 0 < η
  pace : r.γ < Restoration.top r
  slots : Pins.Slots r.g r.ν d
  dp : 0 < D
  cut : D < selectionCut29 ε
  arms : 5+4/D^2 ≤ r.C
  probe : Stop.High B (fun _ => Stop.probed B r.β r.γ r.c)
  pack : ∀ A : ℝ, 0 < A → Stop.High B (fun _ => Stop.packed B A r.C M₀)

namespace Setup

/-- §4.1, Steps 1–2. All costs are for the unconditioned sample.
There is no conditioning on the existence of a first crossing. -/
theorem whole (S : Background.Solution a T) (p : Setup S.extended τ) :
    ∃ Z A : ℝ, 0 < Z ∧ 0 < A ∧ Stop.High S.extended
      (fun _ => Stop.Whole p.r S.extended A p.D Z p.M₀) := by
  obtain ⟨u,m,cl⟩ := p.r.clocks S.extended
  have law := FirstEquality.proposition_3_14_plain S cl p.ep p.slots p.pace p.test p.gaps p.base
  have ins := Specification.equip S cl p.ep p.slots p.pace p.test p.gaps p.et
    p.numbers.step p.test.1 p.reach p.room
  obtain ⟨Z,zp,f,h,l⟩ := ((eventually_gt_atTop 0).and
    (law.and (ins.and (Stop.pressure p.r p.delta)))).exists
  obtain ⟨D₁,_,m₁,g⟩ := f
  obtain ⟨D₂,_,m₂,q⟩ := h
  let b := Reduction.lim p.r.g p.k p.η
  have pos : ∀ᶠ A : ℝ in 𝓝[>] 0, 0 < A := self_mem_nhdsWithin
  obtain ⟨A,ap,bill,K,fk,data⟩ := (pos.and
    ((g _ p.dp (p.cut.trans_le m₁)).and (q _ p.dp (p.cut.trans_le m₂) b))).exists
  obtain ⟨C,seq⟩ := data.exists
  have alert := TwoChords.Paper.all_alerts (M₀:=p.M₀) p.numbers p.et le_rfl cl fk seq
    p.indices p.slim p.small (p.slots.d_lt le_rfl).le
  exact ⟨Z,A,zp,ap,Stop.finish ap p.cap p.probe (p.pack A ap)
    (l _ p.dp (p.cut.le.trans (selectionCut29_one _)) p.arms) bill alert⟩

end Setup

end
end CoulombR3.Section4.Rates

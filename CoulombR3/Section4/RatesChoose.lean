import CoulombR3.Section4.RatesEarly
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
  firstRank Sync.size

variable {G : ℕ} {p : LocalTestParams}

/-- Selection after the entire coordinate mesh has been fixed. -/
lemma choose_setup (B : ExtendedBackground) (tp : 0 < τ) : Nonempty (Setup B τ) := by
  obtain ⟨M₀,pack⟩ := Stop.packing_law B
  obtain ⟨r₀,u,h⟩ := choose_early M₀ tp
  obtain ⟨b₀,k,l⟩ := listed u
  obtain ⟨θ,th,ti,sm,sc,ts⟩ := (positive.and ((linear l.1 26).and
    ((linear u.base.hnu_pos 100).and ((below u.p.hnu_pos).and
      (below (by norm_num : (0:ℝ) < 1/100)))))).exists
  let η := θ/2
  have et : 0 < η := half_pos th
  have ee : η < θ := half_lt_self th
  obtain ⟨ε,ep,el⟩ := (u.small.and (below th)).exists
  let D := selectionCut29 ε / 2
  have dp : 0 < D := half_pos (selectionCut29_pos ep.1)
  have cut : D < selectionCut29 ε := half_lt_self (selectionCut29_pos ep.1)
  let C := 5 + 4/D^2
  have cp : 0 < C := by unfold C;positivity
  obtain ⟨γ,gp,gt,ge,gs,gu,gu'⟩ := (positive.and ((linear th 2).and ((linear tp 4).and
    ((below u.p.hnu_pos).and ((below (by norm_num : (0:ℝ) < 1/20)).and
      (below (show 0 < Restoration.top u by unfold Restoration.top;positivity [u.p.hnu_pos]))))))).exists
  let β := γ/2
  obtain ⟨c,hc,probe⟩ := Stop.probe_law B β gp gu
  let d := u.ν (u.g+1) / 200000
  have z : 0 < u.ν (u.g+1) := u.base.hnu_pos
  have sl : Pins.Slots u.g u.ν d := Pins.Powers.slots u.ha u.p.hnu_pos
    (show 0 < d by unfold d;positivity) (by change d < u.ν (u.g+1)/100000;unfold d;linarith)
  let r : Coordinates.Range := { u with β := β, γ := γ, C := C, c := c
                                        hβ := half_pos gp, hβγ := half_lt_self gp, hγ := gu
                                        hC := cp, hc := hc }
  have listed' : Listed r b₀ k := l
  exact ⟨{
    r := r, M₀ := M₀, r₀ := r₀, b₀ := b₀, k := k, ε := ε, η := η, θ := θ, d := d, D := D
    base := ⟨h.ranks.star,h.ranks.threshold,h.ranks.visible,h.plain⟩
    cap := h.ranks.cap, delta := h.delta, slim := h.slim, rate := h.rate, fine := ge
    gaps := h.gaps, reach := h.reach, test := listed'.test, indices := listed'.indices ti.le
    numbers := ⟨⟨h.tiny,sc.le,ee.trans ts,gs.le,th⟩,h.narrow,gt.le,ee.le⟩
    small := sm.le, room := ⟨h.seed,h.slow,h.vis,th,el.le⟩
    ep := ep, et := et, pace := gu', slots := sl, dp := dp, cut := cut, arms := le_rfl
    probe := probe, pack := fun A ap => pack A C ap cp
  }⟩

/-- All parameters in the stopped bound are obtained from the solution and
the error exponent, independently of the number of particles. -/
theorem stopped (S : Background.Solution a T) (tp : 0 < τ) :
    ∃ (r : Coordinates.Range) (M₀ : ℕ) (A D Z : ℝ), 0 < A ∧ 0 < D ∧ 0 < Z ∧
      r.δ < τ ∧ 4*r.γ < τ ∧ Stop.High S.extended (fun _ => Stop.Whole r S.extended A D Z M₀) := by
  obtain ⟨p⟩ := choose_setup S.extended tp
  obtain ⟨Z,A,zp,ap,h⟩ := p.whole S
  exact ⟨_,_,_,_,_,ap,p.dp,zp,p.rate,p.fine,h⟩

end
end CoulombR3.Section4.Rates

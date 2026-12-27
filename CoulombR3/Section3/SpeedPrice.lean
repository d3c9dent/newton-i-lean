import CoulombR3.Section3.SpeedGain
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

variable (num : LocalNumbers r θ η) (row : Row r.p ρ h)

variable (st : Stage r B A b₀ η ρ h k hn hc I₀ (a.J.map H.hom) e Q)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (cut : a.cut = none)
    (lo : 1/3-ρ ≤ M)

def limit (r : Coordinates.Range) (k : ℕ) (η : ℝ) := lim r.g k η + 1

lemma Stage.card (v : Stage r B A b₀ η ρ h k hn hc I₀ (a.J.map H.hom) e Q) :
    Fintype.card a.J.verts ≤ limit r k η :=
  Route.inside_size v.grown.done.2.2.2.2.1

def Within (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (L : RoughSpatialField) (l : ℕ) (ρ h θ : ℝ) (n : ℕ) :=
  baseFee r B A L l * ENNReal.ofReal (Real.log n)^3 * power n (spend r ρ h θ) ≤ power n (goal r θ)

include run st row lo cut in
lemma quote_cost (en : Within r B A data.field (limit r k η) ρ h θ n) :
    ((quote a B data.field (limit r k η) M ρ h θ).test (Seat.zero a)).Costs B U A θ := by
  have pn := run.ready.setup.prices.one
  apply Bill.cheap
  unfold Bill.Affordable quote
  dsimp only
  refine (mul_le_mul' le_rfl (velocitygain run.ready.setup.prices.toStable st.card lo row.pos)).trans ?_
  refine le_trans ?_ (en.trans (goal_le pn cut))
  rw [mul_left_comm,←power_plus run.panel.positive]
  exact le_of_eq (by unfold priceExp gainExp spend;congr 2;ring)

include st vc lo cut row num in
lemma price (ap : 0 < A)
    (peak : ∃ j ∈ (a.J.map H.hom).edgeSet, (n:ℝ)^(M-θ) ≤ Section3.total B A (labels hn hc) j) :
    ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤
      power n (priceExp r h θ M) := by
  obtain ⟨j,m,p⟩ := peak
  refine ENNReal.ofReal_le_ofReal (two_edges vc ap ?_ ?_ m p st.two st.cost)
  · rw [top_coarse cut,Restoration.top]
    linarith [row.low,row.floor,r.p.a_eq,r.p.hnu_lt,r.p.a_pos]
  rw [top_coarse cut,Restoration.top]
  linarith [row.high,num.small,r.p.hnu_lt,r.hz,r.hu']

lemma endpoints {i j : Fin n} (a : Route r H) (m : s(i,j) ∈ (a.J.map H.hom).edgeSet) :
    ∃ x y : a.J.verts, code a x = i ∧ code a y = j := by
  have h : (a.J.map H.hom).Adj i j := m
  obtain ⟨u,v,g,rfl,rfl⟩ := h
  exact ⟨⟨u,a.J.edge_vert g⟩,⟨v,a.J.edge_vert g.symm⟩,rfl,rfl⟩

end
end CoulombR3.Section3.VelocityTest

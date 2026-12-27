import CoulombR3.Section3.SpeedDouble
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

variable (num : LocalNumbers r θ η)
    (st : Retry r B A b₀ η k hn hc I₀ (a.J.map H.hom) e f)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (cut : a.cut = none) {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
    (life : (Seat.zero a).Lives B U bM d Z A k (b+1) hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)
    (check : Checked B A d P a.q (project a.q t₀))

def redo (r : Coordinates.Range) (n : ℕ) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) : Plan r n 1 :=
  fun a _ => (double a B C L).test (Seat.zero a)

include run pr num in
lemma pay_repeat (lg : logOK r.p A n) (hit : repeated r B A hn hc)
    (stp : step n ≤ lag n) (en : EnoughR r B C A θ (limit r k η) n)
    (paid : (1+sizeR r B) * here n ≤ TreeVolume.allowance n)
    (out₁ : Outbound B A P) :
    (file (redo r n B C data.field) B U A θ).Admits B U bM d ε D₀ Z A b₀ η k b hn hc := by
  obtain ⟨I,D,e,f,s⟩ := retry run pr lg hit
  refine enroll s.grown 0 ?_
  intro H a eq cut vc
  subst D
  have vis : Illuminated a B A P := retry_seen num s vc run.panel.pos
  refine ⟨double_cost run s cut stp en,Bill.checked_capture vc run.ready _
    (retry_price s vc cut run.panel.pos) ?_⟩
  intro t life check z rel
  by_cases h : InternallyTree a
  · obtain ⟨_,_,g⟩ := in_tree run pr s vc life rel check vis h paid out₁
    exact .inr g
  exact .inl (cyclical vc life rel check run.panel vis h)

variable (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
include num fk seq

/-- §3.13, p:repeatloc. Uniform over the prefix observations of §3.11. -/
theorem proposition_3_17_repeatloc : Stop.Rare r B A D₀ Z M₀ (repeated r B A) := by
  obtain ⟨_,u⟩ := seq.exists
  have ap := u.panel.pos
  refine probability_bound fk u.ready.room (zero_le_one' ℝ) ?_ (seq.mono (fun _ t => t.ready))
  filter_upwards [seq,logs r.p ap,step_eventually,amount (retry_margin num u.ready.room)
    (retryBase r B C A (limit r k η)) (retry_fin r B C A (limit r k η)) 3,
    pay_constant (show -(1/5:ℝ) < -(1/10:ℝ) by norm_num) (1+sizeR r B),
    outbound r B ap] with n t g y j v c _
  exact file_covers (redo r n B C data.field) (by simpa using Real.one_le_rpow t.ready.setup.prices.one num.pos.le)
    (fun p h => pay_repeat t p num g h y j v (c _ p.pref))

def pairTests (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) : Mark :=
  fun {_} {P} _ _ => ∃ e f : LocalEdge P, e.Adj f ∧ Stop.pairAt B r.p A e f P.t₁

theorem pairs : Stop.Rare r B A D₀ Z M₀ (pairTests r B A) := by
  refine rare_split (proposition_3_16_velocitytests num fk seq)
    (proposition_3_17_repeatloc num fk seq) ?_
  filter_upwards with n P hn hc _ h
  obtain ⟨e,f,g,h|h|h⟩ := h
  · exact .inl ⟨e,f,g,.inl h⟩
  · exact .inr ⟨e,f,g,h⟩
  exact .inl ⟨e,f,g,.inr h⟩

end
end CoulombR3.Section3.VelocityTest

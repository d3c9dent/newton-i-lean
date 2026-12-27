import CoulombR3.Section3.AnchorVolume
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

namespace Mount
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

variable {y : Input h.slot} {test : Input h.slot → ℝ≥0∞} {mt : Measurable test}

variable (v : h.Witness B U L bM l P mode (record a (project a.q t₀) z₂).1 y)

variable (tab : Pins.Timetable P B U r.base A d bM)
  (li : Licensed r U P B A) (ok : Scale r B A P)
  (fund : Frame.Funds r B U bM l n) (bm : 0 ≤ bM) (card : Fintype.card a.J.verts ≤ l)
  (band : ¬h.slow → t₀ (name e) ∈ Pins.centralBand B U e bM)
  (level : e.initialScale ≤ M)

variable (run₁ : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
  {price₀ J₀ : ℝ≥0∞} {req : Pins.Request n}

def offer (B : ExtendedBackground) (U : Pins.Calibration) (bM : ℝ) (L : RoughSpatialField)
    (l : ℕ) (M : ℝ) (test : Input h.slot → ℝ≥0∞) (mt : Measurable test)
    (price₀ : ℝ≥0∞) : Specification.Test a where
  seat := Seat.zero a
  majorant y := price₀ * h.bill B U bM L l M test mt y
  measurable := measurable_const.mul (h.bill_m)

include fund bm in
lemma afford (law : UniformFees r B U A n) (low : (n:ℝ)^(-(1/3:ℝ)) ≤ M)
    (pay : h.costed B U A J₀ test) (mt : Measurable test)
    (saving : price₀ * invoice r B U bM A l n h.mark M J₀ ≤ a.target θ) :
    (h.offer B U bM L l M test mt price₀).Costs B U A θ := by
  change (∫⁻ y, price₀ * h.bill B U bM L l M test mt y ∂(Seat.zero a).pins B U A) ≤ _
  rw [lintegral_const_mul _ h.bill_m]
  exact (mul_le_mul_right (h.lemma_3_21_anchorvolume fund.pn bm low law pay mt) _).trans saving

include num vc g att u li ok fund bm card level run₁ in
lemma collect (mt : Measurable test)
    (cap : ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤ price₀)
    (legal : a.Legal B U A k b hn hc req) (given : name e ∈ req.prescribed)
    (cost : ∀ t ∈ a.useTimes B U A d bM Z k b hn hc req,
      ∀ z, (Seat.zero a).RelationAt P (project a.q t) z →
      ∀ y, h.Witness B U data.field bM l P h.mark (record a (project a.q t) z).1 y →
        1 ≤ test y) :
    (h.offer B U bM data.field l M test mt price₀).Captures B U bM d Z A k b hn hc 1 := by
  have ht := run₁.ready.tables.tab P vc.1.phys
  refine ⟨req,legal,Seat.unchanged ?_ ?_ ?_⟩
  · exact Pins.eligible_meas ht _ _ legal.2.2
  · exact fun t m => Seat.original vc (legal.sub m) (Nat.le_succ b)
  intro t m z rel
  have q := Seat.original vc (legal.sub m) (Nat.le_succ b)
  have w := h.major num vc g run₁.panel q rel att u ht li ok fund bm card
    (fun _ => booked num vc u ht li legal given m) level mt (cost t m z rel)
  exact (raw_le vc run₁.panel.pos _ _ _).trans (cap.trans (le_mul_of_one_le_right' w))
end Mount

end
end CoulombR3.Section3.Anchor

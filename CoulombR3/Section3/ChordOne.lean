import CoulombR3.Section3.ChordIndicator
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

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
    (panel : Panel r B U bM ε d Z D₀ A C k (b+1) n data)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

open Pivot
namespace Single
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

variable {y : Input h.slot} {test : Input h.slot → ℝ≥0∞} {mt : Measurable test}

variable (v : h.Witness B U L bM l P mode (record a (project a.q t₀) z₂).1 y)


variable (lit : Illuminated a B A P) (ch : Checked B A d P a.q (project a.q t₀))
    {C₁ H₁ : ℝ} (f₁ : Rates B W C₁ H₁ n) (cl : Clear h.toFrame (gap n) (floorV n) y)

variable (profile : U.fits e G₁) (bm : 0 ≤ bM) (near : |pin (t₀ (name e))-G₁.tau| ≤ bM*G₁.h)
    (paid : Rates B (Frame.reach B r U) (spacing U bM) (Mount.width r B U) n)

variable (tg : Tight B data.field n) (card : Fintype.card a.J.verts ≤ l)
    (source : Contact r B A n)

variable (run₁ : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
  (li : Licensed r U P B A) (ok : Scale r B A P) (fund : Frame.Funds r B U bM l n)
  {price₀ J₀ : ℝ≥0∞} {req : Pins.Request n} {w : a.J.verts × a.J.verts}
  (legal : a.Legal B U A k b hn hc req) (given : name e ∈ req.prescribed)
  (miss : loose a w)

lemma laws_of_card (h : Frame D I) {μ : Others h.slot → Measure RoughPin}
    (small : Fintype.card I ≤ l)
    (m : ∀ i, TreeVolume.Control B.Tbar B.T (extent r B) (ceiling r B A)
      (TreeVolume.fee r B A n) (μ i)) : Laws h r B A n l μ :=
  ⟨(Fintype.card_le_of_injective _ Subtype.val_injective).trans small,m⟩

include num vc att u tg card run₁
lemma costed :
    h.costed B U A (Pivot.price r B U A l n)
      (lookup h.toFrame r B U data.field n h.mark) := by
  let μ := fun i : Others h.slot => Mount.measureOf a B U A i.val
  have c : Fintype.card (Core a.q a.J) ≤ l :=
    (Fintype.card_le_of_injective (fun j => (place a j).val)
      (Subtype.val_injective.comp (place a).injective)).trans card
  have law : Laws h.toFrame r B A n l μ :=
    laws_of_card _ c fun j =>
      Mount.ordinary run₁.panel.law _ (PhysicalPin.untagged num vc run₁.panel h att u j.val j.2)
  exact lookup_paid h.toFrame law card tg

include bm paid source li legal given miss in
theorem visible_chord (vis : PhysicalPin.Visible h B A P w) :
    let test := lookup h.toFrame r B U data.field n h.mark
    Measurable test ∧ h.costed B U A (Pivot.price r B U A l n) test ∧
      ∀ t ∈ a.useTimes B U A d bM Z k b hn hc req,
        ∀ z, (Seat.zero a).RelationAt P (project a.q t) z →
        ∀ y, h.Witness B U data.field bM l P h.mark (record a (project a.q t) z).1 y →
          1 ≤ test y := by
  refine ⟨lookup_m _,costed num vc h att u tg card run₁,?_⟩
  intro t m z s y g
  have ht := run₁.ready.tables.tab P vc.1.phys
  obtain ⟨F,f,j⟩ := Mount.near_peak num vc u ht li legal given m
  have l₁ := Seat.original vc (legal.sub m) (Nat.le_succ b)
  have ch := check_original vc.2.1 (legal.sub m)
  have v₁ := PhysicalPin.admits num vc run₁.panel l₁ s h att u ch (U.peak_fits f) bm j
    paid tg source miss vis g
  exact (Set.indicator_of_mem v₁ (fun _ => (1:ℝ≥0∞))).symm.le

include bm paid source li legal given miss lit
theorem lemma_3_22_onechord :
    let test := lookup h.toFrame r B U data.field n h.mark
    Measurable test ∧ h.costed B U A (Pivot.price r B U A l n) test ∧
      ∀ t ∈ a.useTimes B U A d bM Z k b hn hc req,
        ∀ z, (Seat.zero a).RelationAt P (project a.q t) z →
        ∀ y, h.Witness B U data.field bM l P h.mark (record a (project a.q t) z).1 y →
          1 ≤ test y := by
  exact visible_chord num vc h att u bm paid tg card source run₁ li legal given miss
    (PhysicalPin.visible_of_all h lit miss)
end Single

end
end CoulombR3.Section3.OneChord

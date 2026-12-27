import CoulombR3.Section3.AnchorSupport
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

include num vc g panel l₀ rel att u tab li ok fund bm card band level
theorem major (mt : Measurable test)
    (charge : ∀ y, h.Witness B U data.field bM l P h.mark (record a (project a.q t₀) z₂).1 y →
      K ≤ test y) :
    K ≤ h.bill B U bM data.field l M test mt (record a (project a.q t₀) z₂) := by
  have p : 0 < primary n := Rp _ (zero_lt_one.trans_le fund.pn)
  have a₁ := h.lemma_3_20_anchoraccurate num vc g panel l₀ rel att u tab li ok fund bm card band
  obtain ⟨F,f⟩ := (tab.peak e).mpr (central num vc u tab li).1
  have fit := U.peak_fits f
  let m := (record a (project a.q t₀) z₂).1
  let w : PinsLeft h.slot := fun j => m j.val
  unfold bill
  split
  next z =>
    rw [show h.mark = true by simp [mark,z] ] at charge
    refine Model.below_major _ (x:=recorded P e.left e.right 0) p ?_
    intro y₁ hy
    let j := Model.second (m h.slot).1 w y₁
    have v : h.Witness B U data.field bM l P true m j := ⟨rfl,fun _ => rfl,a₁.2 z y₁ hy⟩
    exact ⟨h.in_slow vc panel l₀ att fund fit z hy,h.old_root vc l₀ rel v,
      h.old_relative num vc panel l₀ rel att u v,charge j v⟩
  next z =>
    rw [show h.mark = false by simp [mark,z] ] at charge
    have b := h.velocity num vc panel l₀ rel att u fit z level
    rw [Model.fastBill,Set.indicator_of_mem b]
    let t := pin (t₀ (name e))
    refine Model.above_major _ _ (z':=history P t e.left) p ?_
    intro y₁ hy
    let j := Model.first h.toFrame (m h.slot) w y₁
    have q₀ : h.launch false j = t := congrArg pin (congrArg t₀ (h.label_at att))
    have v : h.Witness B U data.field bM l P false m j := by
      refine ⟨rfl,fun _ => rfl,?_⟩
      rw [q₀]
      exact a₁.1 z y₁ hy
    exact ⟨h.in_size vc panel l₀ att fund (h.time_mem vc panel l₀ att) hy,
      h.old_root vc l₀ rel v,charge j v⟩
end Mount

end
end CoulombR3.Section3.Anchor

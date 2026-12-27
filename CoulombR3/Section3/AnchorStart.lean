import CoulombR3.Section3.AnchorWindow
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
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

def unshear (t : ℝ) (z : PhasePoint) : PhasePoint := (z.1 - min t 0 • z.2, z.2)
lemma undo (t : ℝ) (z : PhasePoint) : unshear t (castPin t z) = z := by simp [unshear,castPin]

namespace Frame
variable (h : Frame D I)
def fast (p : RoughPin) (x : PhasePoint) : Pair :=
  (x, x + h.direct h.slot (unshear p.1 p.2))
lemma fast_m : Measurable (fun z : RoughPin × PhasePoint => h.fast z.1 z.2) := by
  unfold fast
  exact measurable_snd.prodMk (measurable_snd.add ((h.direct_m _).comp
    (show Measurable (fun z : RoughPin × PhasePoint => unshear z.1.1 z.1.2) by
      unfold unshear;fun_prop)))
end Frame

namespace Mount
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

def slow := tagged a.F a.q h.slot.val

include att in
lemma oriented (y : Fin n → PhasePoint) :
    h.direct h.slot (y (a.turn.child h.slot.val).val-y (a.turn.father h.slot.val).val) =
    y e.right-y e.left := by
  have p := h.orient h.slot (fun j => y (code a j))
  rw [h.out_slot.1,h.out_slot.2,att.1,att.2] at p
  unfold VelocityTest.code at p
  rw [h.old_child,h.old_father] at p
  exact p

include att vc l₀ in
lemma slow_iff : h.slow ↔ e.initialScale ≤ slowScale P.N r.p.nu := by
  have p := (l₀.realizes vc).tags hn hc h.slot.val
  change h.slow ↔ (labels hn hc (label a.q h.slot.val)).initialScale ≤ _ at p
  rw [h.label_at att,show labels hn hc (name e) = e from labels_inverse hn hc _] at p
  exact p

include att num vc panel l₀ rel u in
lemma normal (fast : ¬h.slow) (y : PhasePoint) :
    let t := pin (t₀ (name e))
    let p := (record a (project a.q t₀) z₂).1 h.slot
    h.fast p y = (y,y+(history P t e.right-history P t e.left)) := by
  intro t p
  have f := h.forest num vc panel l₀ att u
  have d : h.slot.val.val ∉ a.q.order.R.edgeSet :=
    fun b => fast ((l₀.realizes vc).pair_tag _ b)
  have m := rel.kept _ f
  rw [datum,ite_eq_right (fun z => d z.1),TreeVolume.truth,Restoration.segment] at m
  have v : project a.q t₀ h.slot.val = t₀ (name e) := congrArg t₀ (h.label_at att)
  rw [v] at m
  have r : p.2 = z₂.1 h.slot.val := rfl
  have r' : p.1 = t₀ (name e) := v
  rw [Frame.fast,r,r',m,undo,h.oriented att]
end Mount

end
end CoulombR3.Section3.Anchor

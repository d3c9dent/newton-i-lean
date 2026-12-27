import CoulombR3.Section3.AnchorCenters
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

lemma actual_now (P : GroupSystem n) (i : Fin n) (ht : 0 ≤ t) :
    actual P i t = history P t i := by simp [actual,pin,max_eq_left ht,castPin,min_eq_right ht]

include vc v in
lemma clock_read (x : H.verts) (m : x ∈ a.J.verts) :
    epoch a (h.bundle y) x = (table a (project a.q t₀)).anchor x :=
  epoch_eq vc (fun j => v.times _ j) _ m

include vc v l₀ rel
lemma old_root :
    ‖z₂.2 - h.origin B U L mode y‖ ≤ Frame.budget r B U bM l mode n := by
  have u := root_mem l₀ vc
  have a₁ := v.close h a.entry _ (show rootAt (Seat.zero a) (project a.q t₀) ∈
    Icc (-B.Tbar) P.t₁ from ⟨by linarith [u.1,B.hTbar],u.2⟩)
  rw [actual_now _ _ u.1] at a₁
  rw [origin,h.clock_read vc v a.origin a.stay,norm_sub_rev,rel.root]
  exact a₁

include num panel att u
lemma old_slot :
    h.stamp y ∈ Icc (-B.Tbar) P.t₁ ∧
    z₂.1 h.slot.val = actual P (code a (h.old h.slot)) (h.stamp y) -
      actual P (code a (h.before (h.old h.slot))) (h.stamp y) := by
  have q₀ := l₀.realizes vc
  have z := rel.kept _ (h.forest num vc panel l₀ att u)
  have f : a.turn.child h.slot.val ∈ a.J.verts :=
    (h.old_child h.slot) ▸ (h.old h.slot).property
  unfold VelocityTest.code
  rw [h.old_child,h.old_father,z,datum,stamp]
  by_cases m : h.slot.val.val ∈ a.q.order.R.edgeSet
  · have c : h.slot.val ∉ (Seat.zero a).use := Set.notMem_empty _
    rw [ite_eq_left m,ite_eq_left (And.intro m c),h.clock_read vc v _ f]
    have b : 0 ≤ (table a (project a.q t₀)).anchor (a.turn.child h.slot.val) := le_max_right ..
    rw [actual_now _ _ b,actual_now _ _ b]
    exact ⟨⟨by linarith [B.hTbar],q₀.fits _⟩,rfl⟩
  rw [ite_eq_right m,ite_eq_right (fun z => m z.1),v.atSlot,TreeVolume.truth,
    Restoration.segment,cast_sub]
  exact ⟨q₀.clock _,rfl⟩

lemma old_relative :
    ‖z₂.1 h.slot.val - h.relative B U L mode y‖ ≤ 2 * Frame.budget r B U bM l mode n := by
  obtain ⟨b,c⟩ := h.old_slot num vc panel l₀ rel att u v
  rw [c,relative,norm_sub_rev,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (v.close h _ _ b) (v.close h _ _ b))
end Mount

end
end CoulombR3.Section3.Anchor

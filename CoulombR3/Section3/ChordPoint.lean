import CoulombR3.Section3.ChordContact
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
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

open Pivot
namespace PhysicalPin
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

variable {y : Input h.slot} {test : Input h.slot → ℝ≥0∞} {mt : Measurable test}

variable (v : h.Witness B U L bM l P mode (record a (project a.q t₀) z₂).1 y)


variable (lit : Illuminated a B A P) (ch : Checked B A d P a.q (project a.q t₀))
    {C₁ H₁ : ℝ} (f₁ : Rates B W C₁ H₁ n) (cl : Clear h.toFrame (gap n) (floorV n) y)

def ClearPin (a : Route r H) (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n)
    (i : Core a.q a.J) :=
  Seen B A P (a.turn.child i.val).val (a.turn.father i.val).val

structure Visible (h : Mount a) (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n)
    (w : a.J.verts × a.J.verts) : Prop where
  edge : Seen B A P (code a w.1) (code a w.2)
  left : Triangle h.toFrame w.1 w.2 → ClearPin a B A P (h.idx w.1)
  right : Triangle h.toFrame w.2 w.1 → ClearPin a B A P (h.idx w.2)

lemma visible_of_all {w : a.J.verts × a.J.verts} (all : Illuminated a B A P)
    (miss : loose a w) : Visible h B A P w := by
  have g (i : Core a.q a.J) : ClearPin a B A P i := by
    apply all
    apply Subgraph.mem_edgeSet.mp
    rw [←a.turn.names];exact i.2
  exact ⟨all miss.1,fun _ => g _,fun _ => g _⟩

include vc panel l₀ ch
lemma checked (i : Core a.q a.J) (pin₁ : ClearPin a B A P i) :
    let j := i.val
    let u := (a.turn.child j).val
    let v := (a.turn.father j).val
    let s := project a.q t₀ j
    P.r u v (pin s) * P.qScale u v (pin s) ≤ (n:ℝ)^(-1/2+1/100+alpha0/2) ∧
    -P.pulseInitialWindow u v B.Tbar ≤ s := by
  intro j u v s
  have r₁ := l₀.realizes vc
  have a₁ : Seen B A P u v := pin₁
  have t := ch j hn hc
  dsimp only at t
  rw [label_name a.turn,physical_price r₁.prefixes hn hc panel.pos (a.turn.ne j),
    r₁.physical_copy.size] at t
  have pn : 1 ≤ (n:ℝ) := by linarith [panel.size]
  refine ⟨?_,(r₁.near_pin panel.lit a.turn j panel.small a₁ (ch j)).2⟩
  have z := t.trans (scale_tight pn panel.small a₁)
  simp only [Pins.scaleAt] at z
  rw [min_eq_left (show max (project a.q t₀ j) 0 ≤ P.t₁ from (r₁.timing j).2.2.2)] at z
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(u,v) (by simpa [u,v] using a.turn.ne j)) with b|b
  · rwa [b.1,b.2] at z
  rwa [b.1,b.2,P.r_symm v u,P.qScale_symm v u] at z

include num rel att u v f₁ cl
lemma sound {x : a.J.verts} (free : h.free x) (p₀ : ClearPin a B A P (h.idx x)) :
    Sound h.toFrame P.t₁ n (h.bundle y) x := by
  let i := h.idx x
  have m : i ≠ h.slot := idx_ne h.toFrame free
  change (h.bundle y i).1 ∈ Icc 0 P.t₁ ∧ ‖(h.bundle y i).2.1‖ ≤ thin n
  have a₁ := cl.2 i m
  have t : h.bundle y i = (project a.q t₀ i.val,z₂.1 i.val) :=
    (merge_other _ _ _ ⟨i,m⟩).trans (v.others ⟨i,m⟩)
  rw [t] at a₁ ⊢
  have x := (h.difference num vc panel l₀ rel att u i m).trans (Frame.shift_le num f₁.pn a)
  have q := checked vc panel l₀ ch i p₀
  have z := wire f₁ (z:=z₂.1 i.val) a₁.1 a₁.2.1 q.2 x q.1
  exact ⟨⟨z.1,((l₀.realizes vc).clock _).2⟩,z.2⟩
end PhysicalPin

end
end CoulombR3.Section3.OneChord

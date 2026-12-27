import CoulombR3.Section3.JoinedSetting
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ}


open Residence
namespace Paper

variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : LocalEdge P}
  {T : Set (Pins.Times n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}

open CoreGraph
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}


variable (rk : 2 ≤ graphNullity (a.J.map H.hom).coe)

variable {I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {a₁ b₁ : ℝ}
    {apex : Option (LocalEdge P)} {M₁ : ℝ}
    {L₁ : Level n (Paper.limit r B) μ C}
    {Y₂ : a.J.verts → ℝ → PhasePoint} {G₁ : SimpleGraph a.J.verts}
    {S₁ : Finset a.J.verts} {h : Mount a}
    {j₁ : Core a.q a.J}
    (occ : Occurrence r B A b₀ η a₁ b₁ k hn hc I₀ (a.J.map H.hom) S₀)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

variable (env : Setting a B U A ε D₀ Z b₀ μ C k hn hc apex)
    (ch : Channels a w₂)
    {s₂ : Slots G₁ (I ⊕ Fin 2)}
    {p₂ : I → RoughPin}
    {Y₃ : a.J.verts → ℝ → PhasePoint}

lemma code_inj (a : Route r H) : Injective (code a) :=
  fun _ _ m => Subtype.ext (Subtype.ext m)

lemma basic_graph (env : Setting a B U A ε D₀ Z b₀ μ C k hn hc none)
    (m : Allowed a B P μ Y₂) :
    RightGraph a L₁ U A P G₁ S₁ none Y₂ := by
  refine ⟨passage env.control env.field,code_inj a,code_mem a,?_,?_,?_,m⟩
  · intro _ _ _ u; cases u
  · intro x y e
    exact ⟨_,labels_at hn hc ((code_inj a).ne e.ne),by simp⟩
  intro _ _ u; cases u

lemma marked_name (att : h.Attached e) :
    Sym2.map (code a) (h.layout.edge h.slot) = name e := by
  rw [h.names]
  change s(code a h.left,code a h.right) = _
  rw [att.1,att.2];rfl

lemma fixed_graph (env : Setting a B U A ε D₀ Z b₀ μ C k hn hc (some e))
    (att : h.Attached e) (rule : L₁.direct = true → FirstRange B A e)
    (m : Allowed a B P μ Y₂) :
    RightGraph a L₁ U A P (dropOne h.toFrame w₂) (sites h.toFrame) (some e) Y₂ := by
  refine ⟨passage env.control env.field,code_inj a,code_mem a,?_,?_,?_,m⟩
  · intro i a₀ g u
    obtain rfl := Option.some.inj u
    rw [←att.1,←att.2]
    have v := (site_iff _ _).mp a₀
    exact ⟨(code_inj _).ne v.1,(code_inj _).ne v.2⟩
  · intro x y adj
    have nm := labels_at hn hc ((code_inj a).ne adj.ne)
    refine ⟨_,nm,?_⟩
    intro u
    rw [Option.some.inj u] at nm
    exact (deleteEdges_adj.mp adj).2
      (Sym2.map.injective (code_inj a) (nm.symm.trans (marked_name att).symm))
  intro d g u
  rw [←Option.some.inj u];exact rule d

lemma fixed_at (att : h.Attached e) (qp : 0 < Q)
    (up : e.initialScale ≤ Q) (dw : Q ≤ 2*e.initialScale) (c : C/Q ≤ L₁.fixed) :
    Fixed L₁ P (sites h.toFrame) (some e) (code a) := by
  refine ⟨fun x xx y yy ne => ⟨e,rfl,Q,qp,up,dw,c,?_⟩⟩
  have z := congrArg (Sym2.map (code a)) (anchored xx yy ne)
  exact ((marked_name att).symm.trans z.symm)
end Paper

end
end CoulombR3.Section3.TwoChords

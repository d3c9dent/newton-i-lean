import NewtonI.Coarse.Blend

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

variable {τ : ℝ} {tag : Set (Ed q)} {I : Type} [Fintype I]
  {data : RoughFieldData B.Tbar B.T} {r : ℕ}
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin}
  {E : Set (Config (Ed q))}
  {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)}
  {s₁ : ℝ} {fixed : {v // ¬outside J v} → RoughPin} {pins : Subtype (outside J) → RoughPin}
  {z₄ : PhasePoint}
lemma force_inside (tree : q.tree.IsTree) (B : Kit)
    (t : Stable J x σ) (p p' : H.verts → RoughPin)
    (agree : ∀ y ∈ J.verts, p y = p' y) :
    (pulses B tree x σ p).force x = (pulses B tree x σ p').force x := by
  have a : ¬∃ v, roughChild q.tree tree x (flags σ) v x := by
    rintro ⟨v,u,_⟩; rw [dist_self] at u; omega
  by_cases h : ∃ v, roughChild q.tree tree x (flags σ) x v
  · have m := t _ h.choose_spec.choose_spec.2
    simp only [pulses,roughIncident,dite_eq_left h,agree _ m]
  simp only [pulses,roughIncident,dite_eq_right h,ite_eq_right a]

lemma restart_eq {u v : ℝ → R3} (L : RoughSpatialField)
    (hu : IntegrableOn u (B.interval)) (hv : IntegrableOn v (B.interval))
    (h : u = v) (s : ℝ) (z : PhasePoint) :
    (L.flow (rootTime B s).property hu).atPhase z 0 =
      (L.flow (rootTime B s).property hv).atPhase z 0 := by
  subst v; rfl

lemma fixed_image (B : Kit) (L : RoughSpatialField) (j : Desk q x)
    (t : Stable J x j.marks) (fixed : {v // ¬outside J v} → RoughPin)
    (pins : Subtype (outside J) → RoughPin) (s : ℝ) (z : PhasePoint) :
    image39 B L j (receive (outside J) fixed pins) s z =
    image39 B L j (receive (outside J) fixed 0) s z := by
  have eq : ∀ v ∈ J.verts, receive (outside J) fixed pins v = receive (outside J) fixed 0 v := by
    intro v h
    let i : {v // ¬outside J v} := ⟨v,not_not.mpr h⟩
    exact ((receive_at _ fixed pins).2 i).trans ((receive_at _ fixed 0).2 i).symm
  exact restart_eq L ((pulses B j.tree x j.marks _).integrable x)
    ((pulses B j.tree x j.marks _).integrable x) (force_inside _ B t _ _ eq) s z

end
end NewtonI.Coarse

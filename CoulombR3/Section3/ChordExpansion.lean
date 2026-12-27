import CoulombR3.Section3.ChordLegs
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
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


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

lemma at_pin (m : h.free v) (b : h.free x) (edge : x = v ∨ h.pred x = v)
    (hs : s ∈ Kick.span B) (hm : M ∈ Kick.span B)
    (ht : t ∈ Kick.span B) (first : tick h p v = s) (last : tick h p x = M) :
    h.walk B L X p x t =
      fly L hm (fly L hs (h.walk B L X p (h.pred v) s +
        h.direct (h.idx v) (p (h.idx v)).2) M + offset h p v x) t := by
  subst s M
  exact representation h m b edge hs hm ht

def Fine (L : RoughSpatialField) (B : ExtendedBackground) (δ : ℝ) :=
  2*δ^2 ≤ δ ∧ 4 * Real.exp (max 1 L.lip * (B.T - -B.Tbar))^2 * δ^2 ≤ δ

lemma expansion (field : RoughShortField L B.Tbar B.T) (fine : Fine L B δ)
    (m : h.free v) (b : h.free x) (edge : x = v ∨ h.pred x = v)
    (a : Same h v p p') (j : p (h.idx v) = (s,z₁,z₂')) {z₃ : R3}
    (j' : p' (h.idx v) = (s,z₁,z₃)) (ok : Open h B δ p v x) (ht : t ∈ Icc 0 B.T)
    (t₀ : |t-tick h p x| ≤ allowance δ v x) :
    (1/3:ℝ) * |t-s| * ‖z₂'-z₃‖ ≤
      ‖(h.walk B L X p x t).1 - (h.walk B L X p' x t).1‖ := by
  have f : tick h p v = s := congrArg Prod.fst j
  have g : tick h p' v = s := congrArg Prod.fst j'
  obtain ⟨l,e⟩ := fixedTime h m b a (f.trans g.symm)
  obtain ⟨d,r₀,h₁⟩ := ok
  rw [f] at d h₁
  have route : tick h p x ∈ uIcc s t ∨
      (|t-tick h p x| ≤ |tick h p x-s|/2 ∧
       Real.exp (max 1 L.lip * (B.T - -B.Tbar))^2*|t-tick h p x| ≤ |tick h p x-s|/4) := by
    by_cases eq : x = v
    · rw [eq,f];exact .inl left_mem_uIcc
    rw [allowance,ite_eq_right eq] at t₀
    have u := h₁.resolve_left eq
    exact .inr ⟨by linarith [fine.1],by linarith [fine.2,mul_le_mul_of_nonneg_left t₀ (sq_nonneg (Real.exp (max 1 L.lip * (B.T - -B.Tbar))))]⟩
  rw [at_pin h m b edge d r₀ (wide ht) f rfl,at_pin h m b edge d r₀ (wide ht) g l.symm,
    j,j',←e,←(parent h m).walk h a s]
  let y := h.walk B L X p (h.pred v) s
  let i := h.idx v
  have q := field.pin_then_return d r₀ (wide ht) (g₁:=fun _ => 0) (g₂:=fun _ => 0)
    integrableOn_zero integrableOn_zero (offset h p v x)
    (y.1 + (h.direct i (z₁,z₂')).1) (y.2+(h.direct i (z₁,z₂')).2)
    (y.2+(h.direct i (z₁,z₃)).2) route
  have l₀ := spatial h i z₁ z₂' z₃
  rw [add_sub_add_left_eq_sub,l₀.2] at q
  have a₁ : y+h.direct i (z₁,z₃) =
      (y.1 + (h.direct i (z₁,z₂')).1, y.2+(h.direct i (z₁,z₃)).2) := by rw [l₀.1];rfl
  change _ ≤ ‖(fly L r₀ (fly L d (y+h.direct i (z₁,z₂')) _ + _) _).1 -
    (fly L r₀ (fly L d (y+h.direct i (z₁,z₃)) _ + _) _).1‖
  rw [a₁];exact q
end Pivot

end
end CoulombR3.Section3.OneChord

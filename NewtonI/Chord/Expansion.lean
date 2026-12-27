import NewtonI.Chord.Legs

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

lemma at_pin (m : h.free v) (b : h.free x) (edge : x = v ∨ h.pred x = v)
    (hs : s ∈ B.interval) (hm : M ∈ B.interval)
    (ht : t ∈ B.interval) (first : tick h p v = s) (last : tick h p x = M) :
    h.walk B L X p x t =
      fly L hm (fly L hs (h.walk B L X p (h.pred v) s +
        h.direct (h.idx v) (p (h.idx v)).2) M + offset h p v x) t := by
  subst s M
  exact representation h m b edge hs hm ht

def Fine (L : RoughSpatialField) (B : Coarse.Kit) (δ : ℝ) :=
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
end NewtonI.Chord

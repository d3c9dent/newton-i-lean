import CoulombR3.Section3.ChordSpeed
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

def curve (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (L : RoughSpatialField) (n : ℕ) (mode : Bool) (o : Input h.slot) (x : V) :=
  h.travel r B U L n mode o x

lemma curve_m (x : V) (t : ℝ) :
    Measurable (fun o => curve h r B U L n mode o x t) :=
  h.travel_m _ _ _ _ _ _ _ measurable_const

lemma curve_c (x : V) (o : Input h.slot) :
    ContinuousOn (curve h r B U L n mode o x) (Kick.span B) := by
  have m : Continuous (follow B n (sourceCap B r U) (h.launch mode o) o.2.1) :=
    by
      have m₀ : Continuous (fun t : ℝ => ((h.launch mode o,o.2.1),t)) :=
        continuous_const.prodMk continuous_id
      simpa only [Function.comp_def] using (follow_cont B n (sourceCap B r U)).comp m₀
  by_cases l : x = h.left
  · exact m.fst.continuousOn.congr (fun t _ => by rw [curve,Frame.travel,l,h.walk_left])
  by_cases u : x = h.right
  · exact m.snd.continuousOn.congr (fun t _ => by rw [curve,Frame.travel,u,h.walk_right])
  have q : h.free x := ⟨l,u⟩
  unfold curve Frame.travel
  let z := h.plant B L (follow B n (sourceCap B r U) (h.launch mode o) o.2.1)
    (h.bundle o) x
  exact ((L.flow (Kick.zero B) (g:=fun _ => 0) integrableOn_zero).continuousOn z).congr
    (fun t ht => by rw [h.walk_free q,Lag.move_at ht])

lemma limited_m (x : V) : Known fun o =>
    Limited B W (curve h r B U L n mode o x) := by
  let score := fun (o : Input h.slot) t =>
    -‖(curve h r B U L n mode o x (t - B.Tbar)).2‖
  have sm (t : ℝ) : Measurable (fun o => score o t) := (curve_m h x _).snd.norm.neg
  have sc (o) : ContinuousOn (score o) (Icc 0 (B.T+B.Tbar)) := by
    refine (((curve_c h x o).comp (continuous_id'.sub continuous_const).continuousOn
      ?_).snd.norm.neg)
    intro t ht
    exact ⟨by dsimp;linarith [ht.1],by dsimp;linarith [ht.2]⟩
  have k : Known (fun o => ∃ t ∈ Icc 0 (B.T+B.Tbar), score o t < -W) :=
    measurableSet_exists_strict_prefix_hit (by linarith [B.hT,B.hTbar]) sm sc
  refine k.neg.congr ?_
  intro o
  constructor
  · intro a t ht
    by_contra! b
    exact a ⟨t+B.Tbar,⟨by linarith [ht.1],by linarith [ht.2]⟩,
      by simp only [score,add_sub_cancel_right,neg_lt_neg_iff];exact b⟩
  rintro f ⟨t,ht,m⟩
  exact m.not_ge (neg_le_neg (f _ ⟨by linarith [ht.1],by linarith [ht.2]⟩))
end Pivot

end
end CoulombR3.Section3.OneChord

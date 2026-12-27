import NewtonI.Chord.Speed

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

def curve (B : Coarse.Kit) (π₀ : Pilot B n) (L : RoughSpatialField) (mode : Bool) (o : Input h.slot) (x : V) :=
  h.travel π₀.space B π₀.D₀ π₀.fixed L mode o x

lemma curve_m (x : V) (t : ℝ) :
    Measurable (fun o => curve h B π₀ L mode o x t) :=
  h.travel_m _ _ _ _ _ _ _ measurable_const

lemma curve_c (x : V) (o : Input h.slot) :
    ContinuousOn (curve h B π₀ L mode o x) (B.interval) := by
  have m : Continuous (followAt π₀.space π₀.D₀ π₀.fixed (h.launch mode o) o.2.1) :=
    by
      have m₀ : Continuous (fun t : ℝ => ((h.launch mode o,o.2.1),t)) :=
        continuous_const.prodMk continuous_id
      simpa only [Function.comp_def,followAt] using (follow_cont π₀.space.D.B π₀.space.n (radius π₀.space.n π₀.D₀ π₀.fixed)).comp m₀
  by_cases l : x = h.left
  · exact m.fst.continuousOn.congr (fun t _ => by rw [curve,Frame.travel,l,h.walk_left])
  by_cases u : x = h.right
  · exact m.snd.continuousOn.congr (fun t _ => by rw [curve,Frame.travel,u,h.walk_right])
  have q : h.free x := ⟨l,u⟩
  unfold curve Frame.travel
  let z := h.plant B L (followAt π₀.space π₀.D₀ π₀.fixed (h.launch mode o) o.2.1)
    (h.bundle o) x
  exact ((L.flow (B.zero) (g:=fun _ => 0) integrableOn_zero).continuousOn z).congr
    (fun t ht => by rw [h.walk_free q,NewtonI.Lag.move_at ht])

lemma limited_m (x : V) : Known fun o =>
    Limited B W (curve h B π₀ L mode o x) := by
  let score := fun (o : Input h.slot) t =>
    -‖(curve h B π₀ L mode o x (t - B.Tbar)).2‖
  have sm (t : ℝ) : Measurable (fun o => score o t) := (curve_m h x _).snd.norm.neg
  have sc (o) : ContinuousOn (score o) (Icc 0 (B.T+B.Tbar)) := by
    refine (((curve_c h x o).comp (continuous_id'.sub continuous_const).continuousOn
      ?_).snd.norm.neg)
    intro t ht
    exact ⟨by dsimp;linarith [ht.1],by dsimp;linarith [ht.2]⟩
  have k : Known (fun o => ∃ t ∈ Icc 0 (B.T+B.Tbar), score o t < -W) :=
    measurableSet_exists_strict_prefix_hit (by linarith [(B.early.trans_le B.span),B.early]) sm sc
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
end NewtonI.Chord


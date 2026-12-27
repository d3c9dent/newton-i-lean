import NewtonI.Spread.Real

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration
variable {H : Full n} {B : Coarse.Kit}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


abbrev side (a : Route r H) (w : a.J.verts × a.J.verts) :=
  s(code a w.1,code a w.2)

def loose (a : Route r H) (w : a.J.verts × a.J.verts) : Prop :=
  a.J.coe.Adj w.1 w.2 ∧ ¬a.q.tree.Adj w.1.val w.2.val

variable {pair : a.J.verts × a.J.verts}

lemma loose.mem (g : loose a pair) : side a pair ∈ H.edgeSet := a.J.adj_sub g.1

lemma loose.ne (g : loose a pair) : code a pair.1 ≠ code a pair.2 :=
  fun h => g.1.ne (Subtype.ext (Subtype.ext h))

lemma loose.out (g : loose a pair) : side a pair ∉ Set.range (label a.q) := by
  rintro ⟨j,p⟩
  have e : j.val = s(pair.1.val,pair.2.val) :=
    Sym2.map.injective (f:=fun x : H.verts => x.val) Subtype.val_injective p
  exact g.2 (show s(pair.1.val,pair.2.val) ∈ a.q.tree.edgeSet from e ▸ j.property)

lemma loose.len (g : loose a pair) : 2 ≤ (twig a.q a.J).dist pair.1 pair.2 := by
  have p := far_pos a.twigs g.1.ne.symm
  have t : (twig a.q a.J).dist pair.1 pair.2 ≠ 1 :=
    fun b => g.2 (dist_eq_one_iff_adj.mp b).2
  omega

def localTime (a : Route r H) (t : Pins.Times n) := t ∘ Sym2.map (code a)
def localWeight (a : Route r H) (w : Sym2 (Fin n) → ℝ) := w ∘ Sym2.map (code a)

lemma name_local (p₁ : Seat a) (j : Core a.q a.J) :
    Sym2.map (code a) ((actualLayout p₁).edge j) = label a.q j.val := by
  let y := (place a j).val
  have h := far_pos a.twigs (place a j).2
  obtain ⟨i,e,f⟩ := points a y h
  have b : i = j := (place a).injective (Subtype.ext (Subtype.ext e))
  subst i
  change Sym2.map (code a) s(y,stem a.twigs a.entry a.entry y) = embedEdge H j.val.val
  rw [first_stem h,a.turn.names j.val,e,f]
  rfl

lemma time_local (p₁ : Seat a) (j : Core a.q a.J) :
    ((record a (project a.q t₀) z₂).1 j).1 = localTime a t₀ ((actualLayout p₁).edge j) := by
  unfold localTime
  rw [Function.comp_apply,name_local]
  rfl

end
end NewtonI.Spread

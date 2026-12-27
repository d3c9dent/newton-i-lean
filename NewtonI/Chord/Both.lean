import NewtonI.Chord.Point
import NewtonI.Anchor.Widths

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
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}

open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

variable {e f : Physical.Edge A.n}
open scoped Sym2

open NewtonI.Coarse (phaseAt)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

open Pivot NewtonI.Anchor.Mount
namespace Actual
variable {h : Mount t₁} {y : Input h.slot} [Short B]
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (g : Ready bg P)
  (mild : Mild P e fixed) (pr : A.H = bg.H) (fld : Coarse.Field A B L) (back : a₀ = B.Tbar)
  (nest : Nested t₁) (loc : Local tm)
  (cert : h.Witness B fixed L P mode (focus t₁.J z₀).1 y)

  (mtch : Physical.Matches bg A A.n) (tr : P.traceSize) (li : P.light)
  {C₁ k₀ : ℝ} (f₁ : Rates k₀ W C₁ H₁ P.N) (cl : Clear h.toFrame (gap P.N) (floorV P.N) y)
  {a₂ : t₁.J.verts × t₁.J.verts}

include g cert in
lemma current (i : t₁.J.verts) (ht : t ∈ P.P.J) :
    ‖h.compare B fixed L mode y i t - P.P.z t (code t₁ i)‖ ≤ secondary P.N := by
  have x₁ := (cert.close h i t ⟨B.zero.1.trans ht.1,ht.2⟩).trans (g.price_lt mode).le
  rw [Mount.actual_now _ _ ht.1] at x₁
  exact x₁

lemma endpoints (h : Mount t₁) (i j : t₁.J.verts) (m : ¬h.free i) (k : ¬h.free j) (ne : i ≠ j) :
    (i = h.left ∧ j = h.right) ∨ (i = h.right ∧ j = h.left) := by
  unfold Frame.free at m k
  push Not at m k
  by_cases u : i = h.left
  · exact .inl ⟨u,k (fun v => ne (u.trans v.symm))⟩
  exact .inr ⟨m u,by by_contra v;exact ne ((m u).trans (k v).symm)⟩

include att g mtch tr li cert f₁ in
lemma both (iso : P.G.isolated P.L e) (ht : t ∈ P.P.J) :
    let Z := fun i => h.compare B fixed L mode y i t
    ‖(Z h.left).2-(Z h.right).2‖ ≤ breadth bg A.b*P.G.Q e+2*thin P.N ∧
      (P.G.path e).r t ≤ ‖(Z h.left).1-(Z h.right).1‖ + 2*thin P.N := by
  intro Z
  have a₁ : ‖Z h.left - P.P.z t e.l‖ ≤ thin P.N := by
    rw [←att.1];exact (current g cert _ ht).trans f₁.sec_le
  have a₂ : ‖P.P.z t e.r - Z h.right‖ ≤ thin P.N := by
    rw [norm_sub_rev,←att.2];exact (current g cert _ ht).trans f₁.sec_le
  have p := Mount.relative_bound g mtch tr li iso ht
  rw [norm_sub_rev] at p
  constructor
  · have d := (norm_snd_le (P.P.z t e.l-P.P.z t e.r)).trans p
    have c := move_cost ((norm_snd_le (Z h.left - P.P.z t e.l)).trans a₁)
      ((norm_snd_le (P.P.z t e.r - Z h.right)).trans a₂)
    simp only [Prod.snd_sub] at c d
    linarith only [c,d]
  rw [norm_sub_rev] at a₁ a₂
  have c := move_cost ((norm_fst_le (P.P.z t e.l - Z h.left)).trans a₁)
    ((norm_fst_le (Z h.right - P.P.z t e.r)).trans a₂)
  exact c.trans (by linarith)

end Actual

end
end NewtonI.Chord

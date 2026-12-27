import NewtonI.Chord.Simulation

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


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

open CoulombR3.Section3.Anchor (pay)
variable {k₀ : ℝ}
open NewtonI.Seed (mu₁)

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

variable {H₁ Q D₁ D₂ : ℝ} {Z₁ Y₁ X₁ : ℝ → PhasePoint}

variable (f : Rates (L.bound+π₀.space.D.B.Emax) W C H₁ n)
  (g : Simulation h B W C H₁ Q T n (h.bundle o) (curve h B π₀ L mode o))
  (c : Clear h (gap n) (floorV n) o)
  (hit : Hit n (curve h B π₀ L mode o x t) (curve h B π₀ L mode o y t))
  (ht : t ∈ Icc 0 T)

include f g c hit ht in
lemma triangle (tri : Triangle h x y) (info : Sound h T n (h.bundle o) x) (d : |t-tick h (h.bundle o) x| < gap n ^ 2) :
    delay n ≤ |t-tick h (h.bundle o) x| ∧
      ‖(curve h B π₀ L mode o x t).1-(curve h B π₀ L mode o y t).1‖ ≤ 3*thin n := by
  let s := tick h (h.bundle o) x
  let Z := curve h B π₀ L mode o
  let v := h.pred x
  have pn := zero_lt_one.trans_le f.pn
  have hs : s ∈ Icc 0 B.T := Icc_subset_Icc le_rfl g.fits info.1
  have ts : t ∈ Icc 0 B.T := Icc_subset_Icc le_rfl g.fits ht
  have move : ‖(Z v s).2-(Z y t).2‖ ≤ π₀.space.D.B.Emax*|t-s|+(H₁*Q + 2*thin n) := by
    apply crossing h tri pn ts hs
    intro u b
    apply g.size _ _ tri.2.2.1 tri.2.1 tri.2.2.2
    rcases b with rfl|rfl
    · exact info.1
    exact ht
  obtain ⟨pos,speed⟩ := g.steps h c tri.1 info
  refine triangle_gain f g.low d.le hit.1 ?_ ?_ hit.2
  · refine (g.sep _ (idx_ne h tri.1) info.1 v y tri.2.2.1 tri.2.1 tri.2.2.2).trans
      (mul_le_mul_of_nonneg_left ?_ f.c)
    have r₁ : ‖(Z v s).1-(Z x s).1‖ ≤ thin n := by rw [norm_sub_rev];exact pos
    have r₂ : ‖(Z x s).1-(Z x t).1‖ ≤ W*|t-s| := by
      rw [norm_sub_rev];exact gentle h π₀ pn (g.bounded x) t ts s hs
    have r₃ : ‖(Z y t).1-(Z y s).1‖ ≤ W*|t-s| := gentle h π₀ pn (g.bounded y) t ts s hs
    have u := move_cost ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add r₁ r₂)) r₃
    change ‖(Z v s).1-(Z y s).1‖ + _ ≤ _ + ‖(Z x t).1-(Z y t).1‖
    linarith only [u]
  · have w : ‖(Z x s).2-(Z x t).2‖ ≤ L.bound*|t-s| := by
      rw [norm_sub_rev];exact free_motion h tri.1 ts hs
    have i : ‖(Z y t).2-(Z v s).2‖ ≤ π₀.space.D.B.Emax*|t-s|+(H₁*Q + 2*thin n) := by
      rw [norm_sub_rev];exact move
    refine (speed.trans (move_cost w i)).trans ?_
    change _ ≤ ‖(Z x t).2 - (Z y t).2‖ + ((L.bound+π₀.space.D.B.Emax)*|t-s| + H₁*Q + 2*thin n)
    exact le_of_eq (by ring)
end Pivot

end
end NewtonI.Chord

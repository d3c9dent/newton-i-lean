import CoulombR3.Section3.ChordSimulation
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


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

variable {H₁ Q D₁ D₂ : ℝ} {Z₁ Y₁ X₁ : ℝ → PhasePoint}

variable (f : Rates B W C H₁ n) (fld : Kick.Field B L)
  (g : Simulation h B W C H₁ Q T n (h.bundle o) (curve h r B U L n mode o))
  (c : Clear h (gap n) (floorV n) o)
  (hit : Hit n (curve h r B U L n mode o x t) (curve h r B U L n mode o y t))
  (ht : t ∈ Icc 0 T)

include f fld g c hit ht in
lemma triangle (tri : Triangle h x y) (info : Sound h T n (h.bundle o) x) (d : |t-tick h (h.bundle o) x| < gap n ^ 2) :
    delay n ≤ |t-tick h (h.bundle o) x| ∧
      ‖(curve h r B U L n mode o x t).1-(curve h r B U L n mode o y t).1‖ ≤ 3*thin n := by
  let s := tick h (h.bundle o) x
  let Z := curve h r B U L n mode o
  let v := h.pred x
  have pn := zero_lt_one.trans_le f.pn
  have hs : s ∈ Icc 0 B.T := Icc_subset_Icc le_rfl g.fits info.1
  have ts : t ∈ Icc 0 B.T := Icc_subset_Icc le_rfl g.fits ht
  have move : ‖(Z v s).2-(Z y t).2‖ ≤ B.Emax*|t-s|+(H₁*Q + 2*thin n) := by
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
      rw [norm_sub_rev];exact gentle h pn (g.bounded x) t ts s hs
    have r₃ : ‖(Z y t).1-(Z y s).1‖ ≤ W*|t-s| := gentle h pn (g.bounded y) t ts s hs
    have u := move_cost ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add r₁ r₂)) r₃
    change ‖(Z v s).1-(Z y s).1‖ + _ ≤ _ + ‖(Z x t).1-(Z y t).1‖
    linarith only [u]
  · have w : ‖(Z x s).2-(Z x t).2‖ ≤ B.L0*|t-s| := by
      rw [norm_sub_rev];exact free_motion h fld tri.1 ts hs
    have i : ‖(Z y t).2-(Z v s).2‖ ≤ B.Emax*|t-s|+(H₁*Q + 2*thin n) := by
      rw [norm_sub_rev];exact move
    refine (speed.trans (move_cost w i)).trans ?_
    change _ ≤ ‖(Z x t).2 - (Z y t).2‖ + ((B.L0+B.Emax)*|t-s| + H₁*Q + 2*thin n)
    exact le_of_eq (by ring)
end Pivot

end
end CoulombR3.Section3.OneChord

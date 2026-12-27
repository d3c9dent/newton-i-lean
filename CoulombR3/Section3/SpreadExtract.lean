import CoulombR3.Section3.SpreadInner
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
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


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

def trials (r : Coordinates.Range) : ℝ := 3*r.g

lemma actual_gap (cy : loopSet ⊤ S₀)
    (sub : (↑S₀ : Set _) ⊆ (a.J.map H.hom).edgeSet)
    (ne : S₀.Nonempty)
    (test : ((n:ℝ)^(2*a₁))⁻¹ ≤ cycleSpan q₀ S₀ ne *
      cycleMinWeight (Section3.total B A (labels hn hc)) S₀ ne)
    (wp : ∀ e ∈ S₀, 0 < Section3.total B A (labels hn hc) e)
    (m : e₀ ∈ S₀) (l : f₀ ∈ S₀) (d : cycleSpan q₀ S₀ ne / 3 ≤ t₀ f₀ - t₀ e₀) :
    Found a B A a₁ (trials r) hn hc t₀ := by
  obtain ⟨E,k,rfl⟩ := inner_loop cy sub
  obtain ⟨e,u,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨f,v,rfl⟩ := Finset.mem_image.mp l
  have m : E.Nonempty := ⟨_,u⟩
  let w := localWeight a (Section3.total B A (labels hn hc))
  have b : ∀ j ∈ E, 0 < w j := fun j h => wp _ (Finset.mem_image_of_mem _ h)
  rw [cycleMinWeight,Finset.inf'_image] at test
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ps : 0 < ((n:ℝ)^(2*a₁))⁻¹ := by positivity
  obtain ⟨j,o,_,g⟩ := fundgap a.twigs k u v m (inner_chords k) (localTime a t₀) d b ps test
  obtain ⟨h,t⟩ := Finset.mem_filter.mp o
  have he : j ∈ a.J.coe.edgeSet := by
    obtain ⟨_,p,_,rfl⟩ := k
    exact p.edges_subset_edgeSet (by simpa using h)
  induction j using Sym2.ind with
  | _ x y =>
    exact ⟨(x,y),⟨he,fun b => t ⟨he,b⟩⟩,g⟩

end
end CoulombR3.Section3.Spread

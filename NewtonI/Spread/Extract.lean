import NewtonI.Spread.Payout
import NewtonI.Spread.Inner
import NewtonI.Seed.Cycle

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
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


open NewtonI.Timing

def trials (r : Coordinates.Range) : ℝ := 3*r.g

variable {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n} {a₁ b₁ : ℝ}

lemma actual_gap (cy : loopSet ⊤ S₀)
    (sub : (↑S₀ : Set _) ⊆ (a.J.map H.hom).edgeSet)
    (ne : S₀.Nonempty)
    (test : P.N^(-2*a₁) ≤ P.span S₀ * cycleMinWeight P.eventW S₀ ne)
    (m : e₀ ∈ S₀) (l : f₀ ∈ S₀) (d : P.span S₀ / 3 ≤ t₀ f₀ - t₀ e₀) :
    Found P a (P.N^(2*a₁)) (trials r) t₀ := by
  obtain ⟨E,k,rfl⟩ := inner_loop cy sub
  obtain ⟨e,u,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨f,v,rfl⟩ := Finset.mem_image.mp l
  have m : E.Nonempty := ⟨_,u⟩
  let w := localWeight a P.eventW
  have b : ∀ j ∈ E, 0 < w j := fun j h => P.event_pos _
  rw [cycleMinWeight,Finset.inf'_image,show -2*a₁ = -(2*a₁) by ring,Real.rpow_neg P.nn.le] at test
  have p := P.nn
  have ps : 0 < (P.N^(2*a₁))⁻¹ := by positivity
  obtain ⟨j,o,_,g⟩ := fundgap a.twigs k u v m (inner_chords k) (localTime a t₀) d b ps test
  obtain ⟨h,t⟩ := Finset.mem_filter.mp o
  have he : j ∈ a.J.coe.edgeSet := by
    obtain ⟨_,p,_,rfl⟩ := k
    exact p.edges_subset_edgeSet (by simpa using h)
  induction j using Sym2.ind with
  | _ x y =>
    exact ⟨(x,y),⟨he,fun b => t ⟨he,b⟩⟩,g⟩

end
end NewtonI.Spread


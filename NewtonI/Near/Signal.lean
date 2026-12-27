import NewtonI.Chord.Paper
import NewtonI.Spread.Paper

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Near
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

open NewtonI.Speed (Sheet Clear)
open NewtonI.Chord (Stock)
variable {Q : Trial A} {k : ℕ} {E : Set (Tree.Sample A.n)}
 {h : Mount t₁} {j : Core t₁.q t₁.J} {ℓ : ℝ}

/-- An edge causing one of the two exceptional alternatives in §8.9. -/
def Raised (P : Trial A) (e : Physical.Edge A.n) :=
  P.N^mu₀ ≤ P.G.w e ∧ P.N^(-2*iota) ≤ P.G.θ e

def Trigger (P : Trial A) (bg : Physical.Background) (D : Full A.n) :=
  ¬Unmarked P bg D ∨ ∃ e : Physical.Edge A.n, key e ∈ D.edgeSet ∧ Raised P e

def scaleMark (bg : Physical.Background) := 1/3 - 5*nu bg

lemma scale_gt (bg : Physical.Background) : mu₀ < scaleMark bg := by
  have a := Anchor.nu_gap bg
  norm_num [scaleMark,mu₀,mu₁] at *
  linarith

lemma scale_marked (a : PrefixOK P ch C₀) (b : e₀ ∈ P.marked (nu bg)) :
    P.N^scaleMark bg ≤ P.eventW e₀ := by
  have l := P.G.fuse_weight P.L (P.sizes a.stop) (Plain.marked_fused a b)
  have k : P.L.nu = nu bg := by rw [Trial.L,a.choice];rfl
  rw [k] at l;exact l

lemma price_key (P : Trial A) (e : Physical.Edge A.n) : P.eventW (key e) = P.G.w e := by
  rw [eventW,Trial.label,edge_key]

lemma signal (a : PrefixOK P ch C₀) (h : Trigger P bg J₀) :
    ∃ e : Physical.Edge A.n, key e ∈ J₀.edgeSet ∧ P.N^mu₀ ≤ P.G.w e ∧
       (P.G.fuse P.L e ∨ P.N^(-2*iota) ≤ P.G.θ e) := by
  rcases h with h|⟨e,m,w,v⟩
  · unfold Unmarked at h
    push Not at h
    obtain ⟨j,u,b⟩ := h
    refine ⟨P.label j,?_,(Real.rpow_le_rpow_of_exponent_le P.one
      (scale_gt bg).le).trans (scale_marked a b),Or.inl (Plain.marked_fused a b)⟩
    rw [key_label_eq P (J₀.edgeSet_subset u)];exact u
  exact ⟨e,m,w,Or.inr v⟩

lemma alone (p : key e ∈ J₀.edgeSet) (x : P.N^mu₀ ≤ P.G.w e)
    (u : ¬Two J₀ P.eventW (P.N^mu₁)) : Only P J₀ e := by
  refine ⟨p,x,?_⟩
  intro j m k
  refine le_of_not_gt fun v => u ⟨j,m,key e,p,k,v.le,?_⟩
  rw [price_key]
  exact (Real.rpow_le_rpow_of_exponent_le P.one mu_gap.2.1.le).trans x

lemma fog (t : Pass bg h₀ H) (vc : Agrees P t)
    (u : ¬Unmarked P bg (subgraph t)) : ¬Clear t := by
  unfold Unmarked at u
  push Not at u
  obtain ⟨j,m,b⟩ := u
  rw [subgraph,Subgraph.edgeSet_map] at m
  obtain ⟨l,hl,rfl⟩ := m
  have p : embedEdge H l ∈ t.F := by
    rw [vc.2.2]; exact ⟨embed_mem_edgeSet (t.J.edgeSet_subset hl),b⟩
  obtain ⟨i,a,no⟩ := t.kept _ p
  have m : i.val ∈ t.J.edgeSet := (embed_inj H a).symm ▸ hl
  rw [←a] at p
  exact fun h => h ⟨i,m⟩ ⟨no,p,notMem_empty _⟩

end
end NewtonI.Near


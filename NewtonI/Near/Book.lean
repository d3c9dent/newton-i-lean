import NewtonI.Near.Receipt
import NewtonI.Near.Dual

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

open NewtonI.Chord.Pivot (Tight)
open NewtonI.Chord (Stock indicator indicator_m)
variable [Short B]
variable (ctx : Context X E ch Mp C₀ C a₀ B L)

def reserve (P : Trial A) (J : Full A.n) (b : J.edgeSet.ncard ≤ Mp) : P.Prescribed Mp :=
  ⟨Reduction.edges J,fun j => P.interquartile (P.label j),(card_edges J).le.trans b,
    fun _ _ => measurableSet_Icc,fun j _ =>
      (div_le_div_of_nonneg_left (P.event_pos j).le (show (0:ℝ) < 2 by norm_num)
        (by norm_num : (2:ℝ) ≤ 20)).trans (P.interquartile_mass _)⟩

lemma reserve_ok (P : Trial A) {J : Full A.n} {b : J.edgeSet.ncard ≤ Mp} {iq} :
    P.CompatibleIQ (reserve P J b) iq := fun _ _ _ => subset_rfl

lemma chord_of_cycle (cy : loopSet ⊤ S₀) (sub : (↑S₀ : Set _) ⊆ (subgraph t₁).edgeSet) :
    ∃ w, loose t₁ w := by
  obtain ⟨_,⟨x,p,c,_⟩,_⟩ := inner_loop cy sub
  by_contra f
  have eq : t₁.J.coe = twig t₁.q t₁.J := by
    apply le_antisymm
    · intro i j m
      exact ⟨m,by by_contra e;exact f ⟨(i,j),m,e⟩⟩
    exact fun _ _ a => a.1
  have a := t₁.twigs.isAcyclic
  rw [←eq] at a
  exact a p c

lemma reserve_stamp (s : P.Stopped) (att : h.Attached e)
    (o : Only P (subgraph t₁) e) {b : (subgraph t₁).edgeSet.ncard ≤ Mp}
    (m : t₀ ∈ timesOf P bg C (decode t₁) (reserve P _ b)) :
    Booked P bg e (project t₁.q t₀ h.slot.val) := by
  have l := mem_label t₁.span h.slot.val
  rw [h.label_at att] at l
  change Booked P bg e (t₀ (label t₁.q h.slot.val))
  rw [h.label_at att]
  exact booked_of s o.heavy (by change key e ∈ Reduction.edges (subgraph t₁)
                                simpa [Reduction.edges] using o.inside) l m

lemma level_of_only (s : Stop.Usable P ch C₀ C) (m : Physical.Matches bg A A.n)
    (g : Ready bg P) (o : Only P J₀ e)
    (z : P.G.fuse P.L e ∨ P.N^(-2*iota) ≤ P.G.θ e) :
    ∃ i : Fin (Speed.bins bg), mu₀ ≤ Speed.exponent bg i ∧
      P.G.Q e ≤ topQ P.N (Speed.exponent bg i) ∧
      ∃ j ∈ J₀.edgeSet, P.N^(Speed.exponent bg i-seedTau bg) ≤ P.eventW j := by
  obtain ⟨i,a,b,k⟩ := weight_grid s (J₀:=J₀) (x:=mu₀)
    ⟨key e,o.inside,by rw [price_key]; exact o.heavy⟩ (by norm_num [mu₀])
  have d := b _ o.inside
  rw [price_key] at d
  exact ⟨i,a,ceiling P.nn ((priced m g o z).trans d),k⟩

end
end NewtonI.Near

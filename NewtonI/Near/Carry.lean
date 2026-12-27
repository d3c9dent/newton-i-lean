import NewtonI.Near.Index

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

def Joint (P : Trial A) (bg : Physical.Background) (J : Full A.n) :=
  Trigger P bg J ∧ (Two J P.eventW (P.N^mu₁) → ¬Unmarked P bg J)

lemma carry (b : Stop.Known X (qChoice bg err h₀) σ)
    (s : Stop.Usable (X y₀) ch C₀ C) (m : Physical.Matches bg A A.n)
    (st : Ready bg (X y₀)) (r : Agrees (X y₀) t₁) (cut : t₁.cut = none)
    (z : Reduction.loss (X y₀).N (X y₀).eventW (subgraph t₁) ≤ negativeAllowance bg)
    (joint : Joint (X y₀) bg (subgraph t₁)) (other : ∃ w, loose t₁ w)
    (size : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg) (num : seedLimit bg ≤ Mp) :
    ∃ i, Seed.Covers (X y₀) t₁ (board b H t₁ i) y₀
      (timesOf (X y₀) bg ch.B (decode t₁) (reserve (X y₀) _ (size.trans num))) 1 := by
  by_cases p : Two (subgraph t₁) (X y₀).eventW ((X y₀).N^mu₁)
  · refine ⟨Fintype.equivFin (Keys bg) none,?_⟩
    rw [board_has]
    exact dual_covers r s.toPrefixOK cut z (joint.2 p) p
  obtain ⟨e,u,v,d⟩ := signal s.toPrefixOK joint.1
  have o := alone u v p
  obtain ⟨i,l,q,j⟩ := level_of_only s m st o d
  obtain ⟨h,a⟩ := Mount.exists_attached o r s.toPrefixOK
  obtain ⟨x,h',y,att⟩ := pick_pair a size
  refine ⟨Fintype.equivFin (Keys bg) (some (i,x)),?_⟩
  rw [board_has,row,y]
  change Seed.Covers _ _ (bid b h' (Speed.exponent bg i)) _ _ _
  intro w hw
  have lit := Retry.all_of_loss cut (z.trans (show negativeAllowance bg ≤ Retry.toll bg by
    rw [Retry.toll,test_a];linarith only [lam_pos bg]))
  refine ⟨⟨⟨⟨_,r⟩,e,att,o,fun x => by contradiction,q,?_⟩,lit,other⟩,?_⟩
  · obtain ⟨u,m,rfl⟩ := part_live hw
    exact fun _ => reserve_stamp s.stop att o m
  exact (part_le _ _ _ _ _).trans ((mul_le_of_le_one_right' (min_le_right ..)).trans
    (ENNReal.ofReal_le_ofReal (price_of_hit r s.toPrefixOK cut z l j)))

include ctx in
lemma chosen (b : Stop.Known X (qChoice bg err h₀) σ) (num : seedLimit bg ≤ Mp)
    (s : Stop.Usable (X y₀) ch C₀ C) (sc : Scene (X y₀) bg I₀ J₀ S₀ k a₁ b₁)
    (test : Joint (X y₀) bg J₀) :
    Explained (board b) (X y₀) ch Mp y₀ := by
  refine ⟨Unit,inferInstance,fun _ _ _ => some (),fun _ => 1,by simp,?_⟩
  rintro _ _
  refine ⟨I₀,J₀,sc.gr,?_⟩
  intro H m
  obtain ⟨x,hx⟩ := sc.gr.connected.nonempty
  obtain ⟨t,r,e,cut,_⟩ := Speed.normal_pass sc.gr s ctx.venue.tuned ctx.venue.matched ⟨x,hx⟩ m
  have size : (subgraph t).edgeSet.ncard ≤ seedLimit bg := e.symm ▸ sc.gr.size
  have loss := sc.gr.loss_small sc.cy.loss_le
  obtain ⟨i,paid⟩ := carry b s ctx.venue.matched (ctx.stable s.toPrefixOK) r cut
    (by rw [e];exact loss) (by rw [e];exact test)
    (chord_of_cycle sc.cy.cycle (by rw [e];exact sc.subset)) size num
  exact ⟨t,_,i,r,e,none_soft cut,reserve_ok _,rfl,paid⟩

end
end NewtonI.Near

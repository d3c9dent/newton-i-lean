import NewtonI.Spread.Level

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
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


open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

lemma live_fee (vc : Agrees P t₁)
    (occ : Scene P bg I₀ (subgraph t₁) S₀ k a₁ b₁) (us : Stop.Usable P ch C₀ C)
    (wm : e₀ ∈ S₀) (sel : removed t₁ = selectCut P e₀)
    (q : Qualifies P (subgraph t₁)) (clear : Unmarked P bg (subgraph t₁))
    (m : seedEta bg ≤ M) (l : floorRate b₁ (subgraph t₁) ≤ M)
    (h : f₀ ∈ (subgraph t₁).edgeSet) (hi : P.N^(M-seedTau bg) ≤ P.eventW f₀) :
    Live t₁ M ∧ coreInv P t₁ ≤ P.N^(discount t₁ M a₁) := by
  obtain ⟨ap,sv⟩ := saving occ.cy.params
  have c := unmarked_clear vc clear
  by_cases rk : graphNullity (subgraph t₁).coe ≤ 1
  · have y := t₁.rank_one ((rank_map _ t₁.conn).le.trans rk)
    refine ⟨⟨c,m,.inl y⟩,(single_price vc occ rk us.stop wm sel h hi).trans
      (Real.rpow_le_rpow_of_exponent_le P.one ?_)⟩
    rw [discount,y,Nat.cast_zero,mul_zero]
    linarith only [sv]
  unfold floorRate at l
  rw [ite_eq_right rk] at l
  obtain ⟨gt,price⟩ := multiple_saving t₁ ap
  have p := Speed.two_edges vc us.toPrefixOK
    (gt.trans (sub_lt_self _ (seedTau_pos bg))) (gt.trans_le (by linarith only [l]))
    h hi (q.resolve_left rk) (occ.gr.loss_small occ.cy.loss_le)
  refine ⟨⟨c,m,.inr l⟩,p.trans (Real.rpow_le_rpow_of_exponent_le P.one ?_)⟩
  unfold discount
  linarith only [price]

def board (b : Stop.Known X (qChoice bg err h₀) σ) (a₁ : ℝ) : Seed.Menu A bg h₀ (Speed.bins bg) :=
  fun _ t i => spreadBid b t (Speed.exponent bg i) a₁

lemma picked (s : Stop.Usable (X y₀) ch C₀ C)
    (tune : Tuned bg ch Mp C₀ A.n) (m : seedLimit bg ≤ Mp)
    (o : Scene (X y₀) bg I₀ J₀ S₀ k a₁ b₁)
    (q : Qualifies (X y₀) J₀) (clear : Unmarked (X y₀) bg J₀) :
    Seed.Explained (board b₀ a₁) (X y₀) ch Mp y₀ := by
  obtain ⟨i,e,l,big,f,u,y⟩ := choose_level s o q
  obtain ⟨w⟩ := windows _ o.cy.cycle
  obtain ⟨x,hx⟩ := o.gr.connected.nonempty
  refine ⟨Unit,inferInstance,fun _ _ _ => some (),fun _ => 1,by simp,?_⟩
  intro _ _
  refine ⟨I₀,J₀,o.gr,?_⟩
  intro H h
  obtain ⟨t,pr,a,r,_,sel,soft,compat,found⟩ := cycle_clocks o.gr s tune h ⟨x,hx⟩ o.cy w m
  subst J₀
  have v := live_fee a o s w.left sel q clear e l u y
  exact ⟨t,pr,i,a,rfl,soft,compat,rfl,offer_covers b₀ v.1 big v.2 (fun _ e => found _ e)⟩


end
end NewtonI.Spread

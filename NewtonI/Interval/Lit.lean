import NewtonI.Interval.Small
import CoulombR3.Section3.WindowCycle

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Interval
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

open NewtonI.Physical.PinLedger
variable {p : LocalTestParams} {s₁ s₂ : ℝ} {i : ℕ}
open NewtonI.Weights NewtonI.Physical.Prefix
variable (hit : Hit P bg p e s₁ s₂) (adj : e.Adj f)
  {E₀ : Set ℝ}

open CoulombR3.Section3.WindowTest (never_cross unlocked)
open CoulombR3.Section3.Coordinates.Tree
variable (rk : graphNullity (subgraph t₁).coe = 0)
  {j₀ k₀ : Core t₁.q t₁.J}
  {v₃ : TreeVolume.Times t₁.q}
  {t₃ : Pins.Times A.n}

open NewtonI.Physical.SyncPin NewtonI.Tree NewtonI.Plain
open CoulombR3.Section3.Pins (Accurate admissible variationCap Tracks restamp)
variable {pr : P.Prescribed Mp}

variable (root : t₁.turn.father j₀.val = t₁.ξ.val)
variable [Short B] (ctx : Near.Context X E ch Mp C₀ C a₀ B L)

open NewtonI.Anchor.Mount (breadth breadth_pos relative_bound size ordinaryCost)
open TreeVolume.Kick
open CoulombR3.Section3.WindowTest (mask joint joint_m mask_m)
open CoulombR3.Section3.Anchor.Model (smallVelocity)

open NewtonI.Coarse (fixedMass)
open NewtonI.Speed (bundle card_core)
open NewtonI.Tree.PriceData
variable (sheet : Sheet Q ch Mp C₀ a₀ t₁) (gp : Stock ch a₀ A.n A.b L)
    (sz : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg)
    (un : k₀.val ∉ tags t₁) (ne : j₀ ≠ k₀)

open FirstEquality (power_plus)
variable {x₁ : ℝ}

variable (pay : Funds bg h₀ C₀ A.n A.b)
open NewtonI.Speed (exponent)

variable (el : TreeVolume.label t₁.q j₀.val = key e)
    (fl : TreeVolume.label t₁.q k₀.val = key f)
    (b : Stop.Known X (qChoice bg err h₀) σ)

variable (duo : Duo P bg e f I₀ J₀) (pair₀ : Duo P bg e f I₀ (subgraph t₁))

open NewtonI.Speed (Marker)
variable {menu : Menu A bg h₀ k} {own : Owners A.n bg h₀ k (Physical.Edge A.n)}

variable (vc : Agrees P t₁) (ap : PrefixOK P ch C₀)
    (high : P.N^(x₁ - seedTau bg) ≤ P.G.w e)
    (floor₁ : 3/10 ≤ x₁) (lp : Listed bg p)

variable {S₁ : Set (Inside t₁)}
open NewtonI.Speed (localLaw)

open CoulombR3.Section3.WindowTest (Ring)
open NewtonI.Chord.Pivot (Tight Triangle)
open NewtonI.Chord.Actual (ClearPin Visible)
variable {w₁ : t₁.J.verts × t₁.J.verts}
    (bridge : Ring t₁.J (key f) → P.N^(-alpha0) ≤ P.G.w f)
    (dark : ¬Two (subgraph t₁) P.eventW (P.N^mu₁))

lemma triangle_cycle {x y : t₁.J.verts} (adj : t₁.J.coe.Adj x y)
    (tri : Triangle h.toFrame x y) :
    Ring t₁.J (label t₁.q (h.idx x).val) := by
  have d₀ := h.layout.edge_mem (h.idx x)
  rw [←h.out_line,h.out_idx tri.1.1] at d₀
  have b : t₁.J.coe.Adj x (h.pred x) := (show (twig t₁.q t₁.J).Adj x _ from d₀).1
  have c : t₁.J.coe.Adj y (h.pred x) := by
    have u := h.layout.edge_mem h.slot
    rw [h.names] at u
    have v : t₁.J.coe.Adj h.left h.right := (show (twig t₁.q t₁.J).Adj _ _ from u).1
    rcases Chord.Actual.endpoints h _ _ tri.2.2.1 tri.2.1 tri.2.2.2 with z|z
    · rw [z.1,z.2];exact v.symm
    rw [z.1,z.2];exact v
  refine ⟨s(x,h.pred x),Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr b,?_⟩,?_⟩
  · have s : (t₁.J.coe.deleteEdges {s(x,h.pred x)}).Adj x y :=
      deleteEdges_adj.mpr ⟨adj,by simp [b.ne,c.ne]⟩
    have t : (t₁.J.coe.deleteEdges {s(x,h.pred x)}).Adj y (h.pred x) :=
      deleteEdges_adj.mpr ⟨c,by simp [adj.ne.symm,c.ne]⟩
    exact fun m => isBridge_iff.mp m (s.reachable.trans t.reachable)
  rw [←name_local (Seat.zero t₁),←h.fixed,←h.out_line,h.out_idx tri.1.1];rfl

def lit (P : Trial A) (t : Pass bg h₀ H) :=
  ∀ j, Ring t.J j → P.N^(-alpha0) ≤ P.eventW j

include b in
lemma litB (t : Pass bg h₀ H) : Known fun y => lit (X y) t :=
  Known.all fun j => (Known.const _).imp (Known.le (measurable_const (a:=(A.n:ℝ)^(-alpha0)))
    (b.labelW j))

lemma visible (ok : lit P t₁) (miss : loose t₁ w₁) (h : Mount t₁) :
    Visible h P w₁ := by
  have a {x y : t₁.J.verts} (adj : t₁.J.coe.Adj x y) (tri : Triangle h.toFrame x y) :
      ClearPin (t₁:=t₁) P (h.idx x) := ok _ (triangle_cycle adj tri)
  refine ⟨?_,a miss.1,a miss.1.symm⟩
  unfold Coarse.Live
  rw [←P.event_pair miss.ne]
  exact ok _ (WindowTest.loose_cycle (a:=t₁) (w₁:=w₁) miss)

lemma alpha_small (bg : Background) : 4*alpha bg ≤ alpha0 := by
  have s := alpha_gap bg
  rw [test_a] at s
  have m := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4)
    (show 1 ≤ (Gcut bg:ℝ)+1 by simp)) (alpha_pos bg).le
  have u := alpha_room bg
  unfold lamStar at u
  linarith only [s,m,u,alpha_pos bg]

include hit pair₀ bridge in
lemma ring_lit : lit P t₁ := by
  intro j cy
  by_cases x : j = key f
  · rw [x,Near.price_key];exact bridge (x ▸ cy)
  by_cases v : j = key e
  · rw [v,Near.price_key]
    exact (Real.rpow_le_rpow_of_exponent_le P.one
      (by norm_num [alpha0,beta0,gamma0] : -alpha0 ≤ 3/10)).trans hit.big.le
  obtain ⟨q,c,rfl⟩ := cy
  have m : CoulombR3.Section3.Spread.onEdges t₁.J q ∈ (subgraph t₁).edgeSet := by
    rw [CoulombR3.Section3.Spread.onEdges_eq,subgraph,Subgraph.edgeSet_map]
    refine ⟨_,?_,rfl⟩
    rw [←t₁.J.image_coe_edgeSet_coe]
    exact ⟨q,(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp c).1,rfl⟩
  exact (Real.rpow_le_rpow_of_exponent_le P.one (neg_le_neg (alpha_small bg))).trans
    (pair₀.fresh _ m v x).1


end
end NewtonI.Interval


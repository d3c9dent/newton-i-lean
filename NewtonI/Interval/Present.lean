import NewtonI.Interval.Buy
import CoulombR3.Section3.WindowSubtract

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

lemma rate_lt (t : Pass bg h₀ H) : Seed.rate bg t.cut < mu₁ := by
  linarith only [(rate_band bg t.cut).2,Spread.lam_room bg,lam_pos bg]

lemma neighbors (P : Trial A) {j : PairId A.n} (nd : ¬j.IsDiag)
    (a : e.l ∈ j ∨ e.r ∈ j) (ne : j ≠ key e) : e.Adj (P.label j) := by
  have u : key (P.label j) = j := Timing.edge_spec _ nd
  refine ⟨fun h => ne (u.symm.trans (congrArg key h.symm)),?_⟩
  rw [←u] at a
  simp only [key,Sym2.mem_iff] at a
  exact a

include hit pair₀ vc ap in
lemma present_main : key e ∈ keptSet t₁ := by
  obtain ⟨j,hj,eq⟩ := upEdge pair₀.first
  induction j using Sym2.ind with
  | _ x y =>
    let w := (P.eventW ∘ embedEdge H) ∘ embedEdge t₁.J
    have z := P.G.N_one
    have top : Seed.rate bg t₁.cut < 3/10 := (rate_lt t₁).trans (by norm_num [mu₁])
    have adj : (Specification.weak t₁.J.coe w (P.N^((3:ℝ)/10))).Adj x y :=
      ⟨hj,by change _ ≤ P.eventW (imageEdge t₁ s(x,y))
             rw [eq,Near.price_key];exact hit.big.le⟩
    obtain ⟨u,h⟩ := WindowTest.start_edge adj.ne (Specification.connect inf_le_left ((vc.high ap le_rfl).part t₁.tree t₁.held.connect)
      (Real.rpow_lt_rpow_of_exponent_lt z top) adj.reachable)
    have w₀ := downEdge (a:=t₁) (j:=s(x,u)) h.1
    by_cases k₀ : imageEdge t₁ s(x,u) = key e
    · rwa [k₀] at w₀
    have nd : ¬ (imageEdge t₁ s(x,u)).IsDiag := by
      change ¬s(x.val.val,u.val.val).IsDiag
      exact fun g => h.ne (Subtype.ext (Subtype.ext (Sym2.mk_isDiag_iff.mp g)))
    have m : e.l ∈ imageEdge t₁ s(x,u) ∨ e.r ∈ imageEdge t₁ s(x,u) := by
      change s(x.val.val,y.val.val) = s(e.l,e.r) at eq
      change e.l ∈ s(x.val.val,u.val.val) ∨ e.r ∈ s(x.val.val,u.val.val)
      rcases Sym2.eq_iff.mp eq with q|q
      · rw [←q.1];simp
      rw [←q.1];simp
    have d₀ := neighbors P nd m k₀
    have v : P.N^((3:ℝ)/10) ≤ P.N^lamStar bg := h.2.trans (hit.low _ d₀)
    exact False.elim ((Real.rpow_lt_rpow_of_exponent_lt z
      (show lamStar bg < 3/10 by
        have j := Spread.lam_room bg
        norm_num [lamStar,mu₁] at j ⊢;linarith only [j])).not_ge v)

lemma from_kept (m : key e ∈ keptSet t₁) :
    ∃ i : Core t₁.q t₁.J, TreeVolume.label t₁.q i.val = key e := by
  obtain ⟨s,u⟩ := Finset.mem_inter.mp m
  have b := (Set.Finite.mem_toFinset _).mp u
  obtain ⟨j',q,d⟩ := Finset.mem_image.mp s
  rw [Subgraph.edgeSet_map] at b
  obtain ⟨y,hy,ey⟩ := b
  have yj : y = j' := embed_inj H (ey.trans d.symm)
  exact ⟨⟨⟨_,mem_edgeFinset.mp q⟩,yj ▸ hy⟩,d⟩


end
end NewtonI.Interval

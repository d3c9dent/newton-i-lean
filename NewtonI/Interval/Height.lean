import NewtonI.Interval.Funds
import NewtonI.Interval.Direct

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

def topQ (p : LocalTestParams) (N M : ℝ) := N^((M-1+4*p.chi)/2)
lemma top_pos (np : 0 < N) : 0 < topQ p N M := Real.rpow_pos_of_pos np _
lemma top_sq (np : 0 < N) : topQ p N M ^ 2 = N^(M-1+4*p.chi) := by
  rw [topQ,←Real.rpow_mul_natCast np.le];congr 1;push_cast;ring

lemma ceilQ (np : 0 < N) {x : ℝ} (h : N^((1:ℝ)-4*p.chi)*x^2 ≤ N^M) : x ≤ topQ p N M := by
  have a : x^2 ≤ topQ p N M^2 := by
    rw [top_sq np]
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np ((1:ℝ)-4*p.chi))
    rw [←Real.rpow_add np,show 1-4*p.chi+(M-1+4*p.chi) = M by ring];exact h
  nlinarith only [a,top_pos (p:=p) (M:=M) np]

include hit in
lemma edgeLevel (s : Stop.Usable P ch C₀ C) (m : key e ∈ J₀.edgeSet) :
    ∃ i : Fin (Speed.bins bg), 3/10 ≤ exponent bg i ∧
      P.G.Q e ≤ topQ p P.N (exponent bg i) ∧ P.N^(exponent bg i-seedTau bg) ≤ P.G.w e := by
  have hp := seedTau_pos bg
  let g : ℕ → Prop := fun j => P.G.w e ≤ P.N^(seedTau bg*j)
  have a : g ⌈2/seedTau bg⌉₊ := by
    have l := Speed.weight_cap s _ m
    rw [Near.price_key] at l
    exact l.trans (Real.rpow_le_rpow_of_exponent_le P.one ((div_le_iff₀' hp).mp (Nat.le_ceil _)))
  have v : ∃ j, g j := ⟨_,a⟩
  let i : Fin (Speed.bins bg) := ⟨Nat.find v,Nat.lt_succ_of_le (Nat.find_min' v a)⟩
  have c : P.G.w e ≤ P.N^(exponent bg i) := Nat.find_spec v
  have d : 3/10 ≤ exponent bg i := le_of_not_gt fun h =>
    (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one h).not_ge (hit.big.le.trans c)
  have z : 0 < Nat.find v := Nat.pos_of_ne_zero fun h => by
    simp only [Speed.exponent,i,h,Nat.cast_zero,mul_zero] at d
    linarith only [d]
  have b := Nat.find_min v (show Nat.find v - 1 < Nat.find v by omega)
  refine ⟨i,d,ceilQ P.nn (hit.wt.trans c),?_⟩
  have eq : exponent bg i-seedTau bg = seedTau bg*(↑(Nat.find v - 1) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ Nat.find v from z),Nat.cast_one,mul_sub,mul_one]
    rfl
  rw [eq]
  exact le_of_not_ge b

include rk sheet gp pay sz un ne in
lemma affordable (lp : Listed bg p) (x : ℝ) :
    localCost Q ch a₀ t₁ (bill j₀ k₀ p x (topQ p A.n x)) {j₀.val} ≤
      power A.n (target t₁) := by
  refine (bill_cost rk sheet sz un ne (top_pos (p:=p) (M:=x) Q.nn) p x).trans ?_
  rw [top_sq Q.nn]
  refine (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (cash sheet gp pay) _) _) _).trans ?_
  change _ * power A.n (x-1+4*p.chi) ≤ _
  rw [←power_plus (n:=A.n) Q.nn,←power_plus (n:=A.n) Q.nn,←power_plus (n:=A.n) Q.nn]
  have z := t₁.rank_one (show graphNullity t₁.J.coe ≤ 1 by
    rw [rank_map _ t₁.conn];exact rk.le.trans (Nat.zero_le _))
  apply FirstEquality.power_le Q.one
  rw [Seed.target,z,Nat.cast_zero,mul_zero]
  unfold seedTau LocalTestParams.chi
  linarith only [lp.range.1,p.hnu_pos]


end
end NewtonI.Interval


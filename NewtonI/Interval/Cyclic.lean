import NewtonI.Interval.Deduct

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

def Quick (P : Trial A) (t : Pass bg h₀ H) (f : Physical.Edge A.n) :=
  (P.G.w f < P.N^(-alpha0) ∧ removed t = some (key f)) ∨
    Two (subgraph t) P.eventW (P.N^mu₁)

def extraLoss (bg : Background) := negativeAllowance bg + lamStar bg

include hit pair₀ vc ap high floor₁ in
lemma general_charge {x : ℝ} (hold : x = 0 ∨
    (x = mu₁ ∧ Two (subgraph t₁) P.eventW (P.N^mu₁))) :
    coreInv P t₁ * P.G.w f ≤ P.N^(extraLoss bg - x - (x₁-seedTau bg)) := by
  have fp := P.G.ww f
  have lo : Seed.rate bg t₁.cut < x₁-seedTau bg := by
    have a := rate_lt t₁
    have b := Anchor.nu_gap bg
    norm_num [mu₁] at a b
    linarith only [a,b,Speed.tau_nu bg,floor₁]
  have he : P.N^(x₁-seedTau bg) ≤ P.eventW (key e) := by rw [Near.price_key]; exact high
  have l := initial_loss hit pair₀
  have b : coreInv P t₁ ≤ P.N^(debt P f + negativeAllowance bg - (x₁-seedTau bg+x)) := by
    rcases hold with eq|⟨eq,d⟩
    · rw [eq,add_zero];exact Speed.one_edge vc ap lo pair₀.first he l
    rw [eq]
    exact Speed.two_edges vc ap (rate_lt _) lo pair₀.first he d l
  have u : P.N^(debt P f)*P.G.w f ≤ P.N^lamStar bg :=
    WindowTest.discount P.G.N_one fp (hit.low _ pair₀.adj)
      (by unfold lamStar;linarith only [lam_pos bg])
  refine (mul_le_mul_of_nonneg_right b fp.le).trans ?_
  rw [show debt P f + negativeAllowance bg - (x₁-seedTau bg+x) =
    (negativeAllowance bg - x - (x₁-seedTau bg)) + debt P f by ring,Real.rpow_add P.nn,mul_assoc]
  refine (mul_le_mul_of_nonneg_left u (Real.rpow_nonneg P.nn.le _)).trans_eq ?_
  rw [←Real.rpow_add P.nn]
  unfold extraLoss;congr 1;ring

include hit pair₀ vc ap high floor₁ in
lemma quick_charge (q : Quick P t₁ f) :
    coreInv P t₁ * P.G.w f ≤ P.N^(extraLoss bg - alpha0 - (x₁-seedTau bg)) := by
  rcases q with ⟨l,c⟩|v
  · have h : (P.G.w e)⁻¹ ≤ P.N^(-(x₁-seedTau bg)) := by
      rw [Real.rpow_neg P.nn.le]
      simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos P.nn _) high
    refine (mul_le_mul ((only_price hit pair₀ vc ap c).trans
      (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg P.nn.le _))) l.le (P.G.ww _).le
        (by have := P.nn;positivity)).trans ?_
    rw [←Real.rpow_add P.nn,←Real.rpow_add P.nn]
    exact Real.rpow_le_rpow_of_exponent_le P.one (by
      unfold extraLoss lamStar; linarith only [lam_pos bg])
  exact (general_charge hit pair₀ vc ap high floor₁ (.inr ⟨rfl,v⟩)).trans
    (Real.rpow_le_rpow_of_exponent_le P.one
      (by linarith only [show alpha0 ≤ mu₁ by norm_num [alpha0,beta0,gamma0,mu₁] ]))

def exponentDue (bg : Background) (p : LocalTestParams) (x fee : ℝ) :=
  extraLoss bg - fee - (x - seedTau bg) + 10*p.chi + nu bg

include ap pay in
lemma swap_bound {fee : ℝ} (p : LocalTestParams)
    (h : coreInv P t₁ * P.G.w f ≤ P.N^(extraLoss bg - fee - (x₁-seedTau bg))) :
    swapRate P t₁ p * ENNReal.ofReal (P.G.w f) ≤ power A.n (exponentDue bg p x₁ fee) := by
  have l := pay.log.trans ((wallet_mono bg A.b1).trans (wallet_paid ap.choice))
  rw [fee_eq,mul_right_comm,mul_right_comm _ (power A.n (10*p.chi)),
    ←ENNReal.ofReal_mul (core_pos ..).le,exponentDue,power_plus (n:=A.n) P.nn,power_plus (n:=A.n) P.nn]
  exact mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _) (ENNReal.ofReal_le_ofReal l)


end
end NewtonI.Interval


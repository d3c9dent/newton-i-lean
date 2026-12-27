import NewtonI.Interval.Chair
import CoulombR3.Section3.WindowJoint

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

def timePrice (R ζ : ℝ) :=
  ENNReal.ofReal ζ * ENNReal.ofReal 10 * ENNReal.ofReal (257*unitBallVolumeR3*R ^ 2)

lemma time_cost {μ : Measure RoughPin} (ctrl : TreeVolume.Control a₀ S R M ζ μ) (rp : 0 < R)
    (E : Set RoughPin) (t : ℝ) (cov : ∀ q ∈ E, |q.1-t| ≤ 5*W) :
    μ E ≤ timePrice R ζ * ENNReal.ofReal W := by
  obtain ⟨m,hp,dom⟩ := ctrl.dom
  let : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total rp).trans_lt ENNReal.ofReal_lt_top⟩
  have dom' : μ ≤ ENNReal.ofReal ζ •
      (volume.prod (m.prod (roughPinVelocityLaw R))) :=
    by
      refine dom.trans ?_
      have w : FreePin.ref a₀ S R m ≤
          volume.prod (m.prod (roughPinVelocityLaw R)) :=
        Measure.prod_mono Measure.restrict_le_self le_rfl
      intro E
      rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul' le_rfl (w E)

  unfold timePrice
  rw [mul_right_comm _ (ENNReal.ofReal (257*_*_)),mul_assoc _ (ENNReal.ofReal 10),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10),show 10*W=(t+5*W)-(t-5*W) by ring]
  refine (measure_mono ?_).trans (roughPin_time_window rp dom')
  intro q eq
  have v := abs_le.mp (cov q eq)
  exact ⟨by linarith,by linarith⟩

variable [∀ v, IsFiniteMeasure (ν v)] {v' : V} {Y D₃ : ℝ} {K' : ℝ≥0∞} {l : ℕ}
    (cap : 1 ≤ Z) (small : Fintype.card V ≤ l) (mass : ∀ y, ν y univ ≤ ENNReal.ofReal Z)
    (ctl : ν u (smallVelocity Y) ≤ K)
    (ctv : ∀ E : Set RoughPin, ∀ t : ℝ, (∀ q ∈ E, |q.1 - t| ≤ 5*D₃) →
      ν v' E ≤ K' * ENNReal.ofReal D₃)

include cap small mass ctl in
lemma mask_cost (W : ℝ) :
    ((Measure.pi ν).prod volume) (mask W Y u) ≤
      area W * (K * ENNReal.ofReal Z^l) := by
  apply phase_cost (mask_m ..) (fun _ h => h.1)
  intro z
  have m : MeasurableSet {p | (p,z) ∈ mask W Y u} :=
    (measurable_id.prodMk measurable_const) (mask_m ..)
  refine (roughPi_update_fiber ν u _ m ?_).trans
    (mul_le_mul' le_rfl (many cap small mass _))
  intro p
  refine (measure_mono ?_).trans ctl
  intro x hx
  simpa only [update_self] using hx.2

include cap small mass ctl ctv in
lemma joint_cost (W : ℝ) (ne : u ≠ v') :
    ((Measure.pi ν).prod volume) (joint W Y D₃ u v') ≤
      area W * (K' * ENNReal.ofReal D₃ *
        (K) * ENNReal.ofReal Z^l) := by
  apply phase_cost (joint_m ..) (fun _ h => h.1.1)
  intro z
  have m : MeasurableSet {p | (p,z) ∈ joint W Y D₃ u v'} :=
    (measurable_id.prodMk measurable_const) (joint_m ..)
  refine (charge_pair ν m ne (fun _ => univ) (fun _ => MeasurableSet.univ)
    (fun _ _ _ _ _ => mem_univ _) ?_ ?_).trans
    (mul_le_mul' le_rfl (many cap small mass _))
  · intro p
    refine ctv _ (p u).1 ?_
    intro x hx
    simpa only [update_self,update_of_ne ne] using hx.2
  · intro p E _ cover
    refine (measure_mono ?_).trans ctl
    intro x hx
    obtain ⟨y,hy⟩ := cover x hx
    simpa only [update_self,update_of_ne ne] using hy.1.2

end
end NewtonI.Interval

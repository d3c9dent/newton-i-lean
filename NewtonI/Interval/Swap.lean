import NewtonI.Interval.Costs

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

open CoulombR3.Section3.WindowTest (renew moved movable moved_bound)
variable {T₀ : Set (Pins.Times A.n)} {K₀ K₁ K₂ : ℝ≥0∞}
    {F₀ : TreeVolume.Times q → ℝ≥0∞}

lemma split_integral {β : Type} [MeasurableSpace β] (μ : Measure β) {g h z : β → ℝ≥0∞}
    (a : K₀ ≤ K₁ + K₂) (fin : K₁ ≠ ⊤) (fin' : K₂ ≠ ⊤)
    (up : (∫⁻ v, K₁ * g v ∂μ) ≤ ∫⁻ v, h v ∂μ)
    (sum : ∀ v, h v + K₂ * g v ≤ z v) :
    (∫⁻ v, K₀ * g v ∂μ) ≤ ∫⁻ v, z v ∂μ := by
  refine le_trans (b:=∫⁻ v, (K₁+K₂)*g v ∂μ)
    (lintegral_mono fun v => mul_le_mul_left a _) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.add_ne_top.mpr ⟨fin,fin'⟩),add_mul,
    ←lintegral_const_mul' _ _ fin,←lintegral_const_mul' _ _ fin']
  exact (add_le_add up le_rfl).trans ((le_lintegral_add ..).trans (lintegral_mono sum))

lemma swap_integral (j : Ed q) (me : MeasurableSet E₀) (m : MeasurableSet T₀)
    (a : K₀ ≤ P.eventμ (TreeVolume.label q j) E₀ * K₁ + K₂)
    (fin : K₁ ≠ ⊤) (fin' : K₂ ≠ ⊤)
    (old : ∀ u ∈ T₀, K₂ ≤ F₀ (project q u))
    (new : ∀ u, u (TreeVolume.label q j) ∈ E₀ →
      ∀ s, update u (TreeVolume.label q j) s ∈ T₀ →
        K₁ * P.eventμ (TreeVolume.label q j) univ + K₂ ≤ F₀ (project q u)) :
    (∫⁻ v, K₀ * omittedIntegral q P.eventμ T₀ v ∂Seed.law P q) ≤
      ∫⁻ v, F₀ v ∂Seed.law P q := by
  have : ∀ e, IsFiniteMeasure (P.eventμ e) := P.event_finite
  have hp := prob_law P q
  have z : Seed.law P q = Measure.pi (P.eventμ ∘ TreeVolume.label q) := by
    unfold Seed.law; simp_rw [tree_law];rfl
  rw [z]
  have l := moved (μ:=P.eventμ) j me m (le_refl (P.eventμ (TreeVolume.label q j) E₀ * K₁))
  refine split_integral _ a (ENNReal.mul_ne_top (measure_ne_top _ _) fin) fin' l ?_
  intro v
  let h := renew P.eventμ (TreeVolume.label q j) E₀ (T₀.indicator (fun _ => K₁))
  have low : K₂ * omittedIntegral q P.eventμ T₀ v ≤ K₂ :=
    mul_le_of_le_one_right' (prob_le_one (μ:=probabilities q P.eventμ))
  by_cases key : Specification.average q P.eventμ h v = 0
  · rw [show Specification.average q P.eventμ _ v = 0 from key,zero_add]
    by_cases no : omittedIntegral q P.eventμ T₀ v = 0
    · rw [no,mul_zero];exact bot_le
    obtain ⟨u,e,rfl⟩ := omitted_live no
    exact low.trans (old u e)
  have some₁ : ∃ y, h (stitch q (v,y)) ≠ 0 := by
    by_contra! none
    exact key (by simp [Specification.average,none])
  obtain ⟨y,yh⟩ := some₁
  obtain ⟨e,s,r⟩ := movable yh
  have u := new _ e s r
  rw [project_stitch] at u
  exact (add_le_add (moved_bound j v) low).trans u


end
end NewtonI.Interval


import NewtonI.Near.Carry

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

def nearAngle (X : Tree.Sample A.n → Trial A) (bg : Physical.Background) (k : ℕ) (a₁ b₁ : ℝ) :=
  {y | ∃ I J S, Scene (X y) bg I J S k a₁ b₁ ∧ Trigger (X y) bg J}

/-- The two alternatives in Proposition nearanglecycle, with A the actual enlarged graph. -/
theorem p_nearanglecycle (s : VP.NewtonSolution a₀ bg.T) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ : ℝ) (m : seedLimit bg ≤ Mp) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = s.base →
       ∀ (X : Tree.Sample A.n → Trial A) E C, Plain.Venue X E ch Mp C₀ C a₀ →
        ∀ k a₁ b₁, Numbers bg k a₁ b₁ →
          Plain.priorLaw A (E ∩ nearAngle X bg k a₁ b₁) ≤ ENNReal.ofReal (L*(n:ℝ)^(-7*seedTau bg)) := by
  obtain ⟨L₁,l₁,p₁⟩ := p_seedprob_source s.base ch Mp C₀ a₀
  obtain ⟨L₂,l₂,p₂⟩ := p_twolarge s ch Mp C₀ m
  have cnt : ∀ᶠ n : ℕ in atTop, (count bg:ℝ) ≤ (n:ℝ)^(seedTau bg/2) :=
    ((tendsto_rpow_atTop (half_pos (seedTau_pos bg))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨_,⟨i⟩⟩ := (Coarse.install ch C₀ s).exists
  let _ : Short i.kit := ⟨s.hT⟩
  refine ⟨L₁+L₂,by positivity,?_⟩
  filter_upwards [p₁,p₂,cnt,tools ch a₀ C₀ s.ha i.kit s.field] with n x y small g
  intro A hn eq X E C w k a₁ b₁ u
  subst n
  obtain ⟨σ,b⟩ := w.read
  let ctx : Context X E ch Mp C₀ C a₀ i.kit s.field :=
    ⟨w,g,Coarse.solution_field s eq rfl,rfl,s.short⟩
  have h₁ := x rfl eq X E C w small (board b) (fun _ => board_ok ctx b)
  have h₂ := y rfl eq X E C w k a₁ b₁ u
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  rintro z ⟨hz,I,J,S,sc,test⟩
  by_cases p : Joint (X z) bg J
  · exact Or.inl ⟨hz,chosen ctx b m (w.prior _ hz) sc p⟩
  have b : ¬(Two J (X z).eventW ((X z).N^mu₁) → ¬Unmarked (X z) bg J) :=
    fun k => p ⟨test,k⟩
  push Not at b
  exact Or.inr ⟨hz,I,J,S,sc,b.2,Or.inr b.1⟩

end
end NewtonI.Near

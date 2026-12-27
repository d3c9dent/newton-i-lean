import NewtonI.Spread.Rebate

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

/-- The two alternatives in Proposition twolarge, for a fixed cycle test. -/
def twoLarge (X : Tree.Sample A.n → Trial A) (bg : Background) (k : ℕ) (a₁ b₁ : ℝ) :=
  {y | ∃ I J S, Scene (X y) bg I J S k a₁ b₁ ∧ Unmarked (X y) bg J ∧ Qualifies (X y) J}

theorem p_twolarge (s : VP.NewtonSolution a₀ bg.T) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ : ℝ) (m : seedLimit bg ≤ Mp) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = s.base →
       ∀ (X : Tree.Sample A.n → Trial A) E C, Plain.Venue X E ch Mp C₀ C a₀ →
        ∀ k a₁ b₁, Numbers bg k a₁ b₁ →
          Plain.priorLaw A (E ∩ twoLarge X bg k a₁ b₁) ≤ ENNReal.ofReal (L*(n:ℝ)^(-7*seedTau bg)) := by
  obtain ⟨L,l,p⟩ := p_seedprob_source s.base ch Mp C₀ a₀
  have cnt : ∀ᶠ n : ℕ in atTop, (Speed.bins bg:ℝ) ≤ (n:ℝ)^(seedTau bg/2) :=
    ((tendsto_rpow_atTop (half_pos (seedTau_pos bg))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨_,⟨i⟩⟩ := (Coarse.install ch C₀ s).exists
  letI : Short i.kit := ⟨s.hT⟩
  refine ⟨L,l,?_⟩
  filter_upwards [p,cnt,spending ch a₀ i.kit s.field] with n x small fee
  intro A hn eq X E C w k a₁ b₁ u
  subst n
  obtain ⟨σ,b⟩ := w.read
  refine (measure_mono ?_).trans (x rfl eq X E C w small (board b a₁) ?_)
  · rintro y ⟨hy,I,J,S,scene,clear,q⟩
    exact ⟨hy,picked (w.prior y hy) w.tuned m scene q clear⟩
  intro H t j d
  exact priced (data:=s.toRoughFieldData) (B:=i.kit) (b₀:=b) w fee
    (Coarse.solution_field s eq rfl) rfl u.range.1.le (saving u).1 t d _


end
end NewtonI.Spread

import NewtonI.Interval.CollectAll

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


open NewtonI.Plain

abbrev Layers (bg : Background) := Option (Fin (Gcut bg+1))

def layer (bg : Background) : Layers bg → LocalTestParams
  | none => testParams bg
  | some i => pinParam bg i.val

lemma legal (bg : Background) (j : Layers bg) : Listed bg (layer bg j) := by
  cases j with
  | none => exact .inl rfl
  | some i => exact .inr ⟨i.val,Nat.le_of_lt_succ i.isLt,rfl⟩

lemma index_layer {p : LocalTestParams} (h : Listed bg p) :
    ∃ j : Layers bg, layer bg j = p := by
  rcases h with rfl|⟨i,m,rfl⟩
  · exact ⟨none,rfl⟩
  exact ⟨some ⟨i,Nat.lt_succ_of_le m⟩,rfl⟩

def interval (X : Tree.Sample A.n → Trial A) (bg : Background) :=
  {y | ∃ p, Listed bg p ∧ ∃ e, Stop.IntervalHit (X y) p e}

lemma layer_sum {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Set Ω} {V : Layers bg → Set Ω} {L : ℝ} (_l : 0 < L)
    (sub : ∀ y ∈ U, ∃ i, y ∈ V i)
    (bound : ∀ i, μ (V i) ≤ ENNReal.ofReal (L*(n:ℝ)^(-7*seedTau bg))) :
    μ U ≤ ENNReal.ofReal ((Fintype.card (Layers bg)*L)*(n:ℝ)^(-7*seedTau bg)) := by
  have m : U ⊆ ⋃ j ∈ Finset.univ, V j := by
    intro y k
    obtain ⟨i,a⟩ := sub y k
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,a⟩⟩
  refine (measure_mono m).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => bound i)).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

/-- Probability of any of the interval tests, with a common threshold for all pin levels. -/
theorem p_interval (s : VP.NewtonSolution a₀ bg.T) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ : ℝ) (m : seedLimit bg ≤ Mp) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = s.base →
       ∀ (X : Tree.Sample A.n → Trial A) E C, Venue X E ch Mp C₀ C a₀ →
          priorLaw A (E ∩ interval X bg) ≤ ENNReal.ofReal (L*(n:ℝ)^(-7*seedTau bg)) := by
  obtain ⟨L,l,p₁⟩ := p_seedprob_direct s.base ch Mp C₀ a₀
  have cnt : ∀ᶠ n : ℕ in atTop, (count bg:ℝ) ≤ (n:ℝ)^(seedTau bg/2) :=
    ((tendsto_rpow_atTop (half_pos (seedTau_pos bg))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨_,⟨i⟩⟩ := (Coarse.install ch C₀ s).exists
  let _ : Short i.kit := ⟨s.hT⟩
  refine ⟨Fintype.card (Layers bg)*L, mul_pos (by exact_mod_cast Fintype.card_pos) l,?_⟩
  filter_upwards [p₁,cnt,Near.tools ch a₀ C₀ s.ha i.kit s.field,funds bg h₀ C₀] with n x small g pay
  intro A hn eq X E C w
  subst n
  obtain ⟨σ,b⟩ := w.read
  let ctx : Near.Context X E ch Mp C₀ C a₀ i.kit s.field :=
    ⟨w,g,Coarse.solution_field s eq rfl,rfl,s.short⟩
  have f : Funds bg h₀ C₀ A.n A.b := by rw [w.scale];exact pay
  apply layer_sum (V:=fun j => E ∩ {y | ∃ e, Stop.IntervalHit (X y) (layer bg j) e}) l
  · rintro y ⟨hy,p,lp,he⟩
    obtain ⟨j,rfl⟩ := index_layer lp
    exact ⟨j,hy,he⟩
  intro j
  apply x rfl eq X E C w small (board b (layer bg j)) (fun _ => board_ok ctx f b (legal bg j))
  rintro _ _ sb y hy ⟨e,he⟩
  obtain ⟨_,_,o⟩ := arise (legal bg j) (w.prior y hy) w.tuned w.matched he
  exact collect_all ctx f b m sb hy o


end
end NewtonI.Interval


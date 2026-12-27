import NewtonI.Spread.Law
import NewtonI.Speed.Ask

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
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
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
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

lemma spanB (a : Route r H) (w : a.J.verts × a.J.verts) :
    Measurable fun p : Pins.Times A.n => spread a p w := by
  let e := s(w.1,w.2)
  let S := ringOf a.twigs e
  have h : S.Nonempty := ⟨e,self_mem a.twigs e⟩
  have d (j) (_ : j ∈ S) : Measurable fun p => localTime a p j :=
    measurable_pi_apply (Sym2.map (code a) j)
  have u := Finset.measurable_sup' h (f:=fun j p => localTime a p j) d
  have v := Finset.measurable_sup' (α:=ℝᵒᵈ) h (f:=fun j p => localTime a p j) d
  convert u.sub v using 1
  funext p
  change _ = (S.sup' h (fun j p => localTime a p j)) p - (S.inf' h (fun j p => localTime a p j)) p
  rw [Finset.sup'_apply,Finset.inf'_apply]
  rfl

def matching (P : Trial A) (t : Pass bg h₀ H) (a₁ : ℝ) : Set (Pins.Times A.n) :=
  {v | Found P t (P.N^(2*a₁)) (trials (Tree.scaleRange bg h₀)) v}

lemma foundB (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H) (a₁ : ℝ) :
    MeasurableSet {p : Tree.Sample A.n × Pins.Times A.n | p.2 ∈ matching (X p.1) t a₁} := by
  simp only [matching,mem_ofPred_eq,Found]
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro w
  show MeasurableSet {p : Tree.Sample A.n × Pins.Times A.n | loose t w ∧ _}
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_le (measurable_const (a:=((A.n:ℝ)^(2*a₁))⁻¹))
    ((measurable_const.mul ((spanB t w).comp measurable_snd)).mul
      ((b.labelW (side t w)).comp measurable_fst)))

def discount (t : Pass bg h₀ H) (M a₁ : ℝ) :=
  -M - 2*a₁ - 12*seedTau bg - 12*Seed.rate bg t.cut*insideCost t.q t.J

def Live (t : Pass bg h₀ H) (M : ℝ) : Prop :=
  Speed.Clear t ∧ seedEta bg ≤ M ∧ (insideCost t.q t.J = 0 ∨ mu₁ ≤ M)

def spreadBid (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H) (M a₁ : ℝ) :
    Bid A t.q where
  gate := {p | Live t M ∧ Maximal (X p.1) (subgraph t) M}
  value p := power A.n (discount t M a₁) *
    omittedIntegral t.q (X p.1).eventμ (matching (X p.1) t a₁) p.2
  gateB := by
    rw [Set.ofPred_and]
    exact (MeasurableSet.const _).inter ((Speed.maxB b _ _).comp measurable_fst)
  valueB := measurable_const.mul (omittedIntegralB b t.q (fun x => matching (X x) t a₁) (foundB b t a₁))

theorem offer_covers {U : Set (Pins.Times A.n)}
    (b : Stop.Known X (qChoice bg err h₀) σ) (g : Live t₁ M)
    (m : Maximal (X y₀) (subgraph t₁) M)
    (cost : coreInv (X y₀) t₁ ≤ (X y₀).N^(discount t₁ M a₁))
    (h : U ⊆ matching (X y₀) t₁ a₁) :
    Seed.Covers (X y₀) t₁ (spreadBid b t₁ M a₁) y₀ U 1 := by
  intro v _
  refine ⟨⟨g,m⟩,mul_le_mul' ?_ (measure_mono (fun _ e => h e))⟩
  rw [min_self,mul_one]
  exact ENNReal.ofReal_le_ofReal cost


end
end NewtonI.Spread


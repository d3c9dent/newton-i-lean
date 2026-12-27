import NewtonI.Speed.Budget

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}

def flatBid (q : Branch H) (test : Trial A → Prop)
    (m : Known (fun y => test (X y))) (x : ℝ) : Bid A q where
  gate := {p | test (X p.1)}
  value _ := power A.n x
  gateB := m.comp measurable_fst
  valueB := measurable_const

lemma flat_covers (m : Known (fun y => test (X y))) (h : test (X y))
    (p : coreInv (X y) t ≤ (X y).N^x) :
    Covers (X y) t (flatBid t.q test m x) y U 1 := by
  intro v _
  exact ⟨h,(part_le _ _ _ _ _).trans ((mul_le_of_le_one_right' (min_le_right ..)).trans
    (ENNReal.ofReal_le_ofReal p))⟩

lemma flat_priced (cal : Calibrated ch Mp C₀ a A.n) (fine : Fine ch a A.n)
    (m : Physical.Matches bg A A.n) (tm : Timer t) (r : Bid A t.q)
    (val : ∀ z, r.value z = power A.n x)
    (goal : ∀ Q, Sheet Q ch Mp C₀ a t → ∀ S : Set (Inside t), S.Nonempty → MeasurableSet S →
      (∀ y ∈ S, Realized X ch Mp C₀ C a t d r tm y) →
      localLaw Q ch a t S * power A.n x ≤ power A.n (target t)) :
    PricedOn X ch Mp C₀ C a t d r := by
  refine ⟨tm,fun _ => power A.n x,measurable_const,fun _ _ _ => (val _).le,?_⟩
  intro Q _ _ _ pr S ms live
  change (∫⁻ y, S.indicator (fun _ => power A.n x) y ∂localLaw Q ch a t) ≤ _
  rw [lintegral_indicator ms,setLIntegral_const,mul_comm]
  rcases S.eq_empty_or_nonempty with i|i
  · simp [i]
  exact goal _ ⟨cal,fine,m,pr⟩ _ i ms live

def Gate (t : Pass bg h₀ H) (u v : t.J.verts) (M ρ : ℝ) (P : Trial A) :=
  (t.cut = none ∧ u ≠ v ∧ height t u ≤ height t v ∧ 1/3 ≤ M+ρ) ∧
  Maximal P (subgraph t) M ∧
  ‖P.P.x (code t u) - P.P.x (code t v)‖ ≤ wide bg P.N M ρ

lemma maxB (b : Stop.Known X (qChoice bg err h₀) σ) (J : Full A.n) (M : ℝ) :
    Known fun y => Maximal (X y) J M := by
  apply Known.each
  exact fun i _ => Known.le (b.labelW i) (measurable_const (a:=(A.n:ℝ)^M))

lemma gateB (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H)
    (u v : t.J.verts) (M ρ : ℝ) :
    Known fun y => Gate t u v M ρ (X y) := by
  have i (x : t.J.verts) := (measurable_pi_apply (code t x)).comp b.origin
  exact (Known.const _).both ((maxB b _ _).both
    (Known.le ((i u).sub (i v)).norm (measurable_const (a:=wide bg (A.n:ℝ) M ρ))))

def ask (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H)
    (u v : t.J.verts) (M ρ h : ℝ) : Bid A t.q :=
  flatBid t.q (Gate t u v M ρ) (gateB b t u v M ρ) (purchase bg M h)

lemma visible {y : Inside t} (s : Realized X ch Mp C₀ C a t d (ask b₀ t u v M ρ h) tm y) :
    ∃ P z, Gate t u v M ρ P ∧ Picture P ch Mp C₀ C a t d (ask b₀ t u v M ρ h) tm z ∧
      focus t.J z = y := by
  obtain ⟨P,z,e,p,rfl⟩ := s
  have a : Gate t u v M ρ (X P.P.x) := p.gate
  exact ⟨P,z,e ▸ a,p,rfl⟩


end
end NewtonI.Speed

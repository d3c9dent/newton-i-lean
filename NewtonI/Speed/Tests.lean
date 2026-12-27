import NewtonI.Speed.Alarm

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
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}

def LightHit (P : Trial A) (e f : Edge A.n) :=
  (∃ j, P.N^P.L.lam ≤ P.G.wQ e j ∧ P.N^(1-P.L.rho)*dyad j^2 ≤ P.G.w f) ∨
  (∃ j, P.N^(-P.L.a) ≤ P.G.DQ e j ∧ P.N^(1-P.L.rho)*dyad j^2 ≤ P.G.w f ∧
    dyad j ≤ P.N^(-P.L.sigma))

def StarHit (P : Trial A) (e f : Edge A.n) :=
  P.N^(1-P.L.rhoStar)*P.G.Q e^2 ≤ P.G.w e ∧ P.N^P.L.lamStar ≤ P.G.w f

def Returns (P : Trial A) (e f : Edge A.n) :=
  P.N^(1-3*P.L.sigma) ≤ P.G.w f ∧ P.N^(-P.L.a/2) ≤ P.G.star e ∧
    P.N^(-(1/1000:ℝ)) ≤ P.G.R e

lemma local_split : P.localHit e f₁ ↔
    LightHit P e f₁ ∨ StarHit P e f₁ ∨ Returns P e f₁ ∨ Stop.IntervalHit P P.L e := by
  constructor
  · rintro (a|b|c|d|e)
    · exact .inl (.inl a)
    · exact .inl (.inr b)
    · exact .inr (.inr (.inl c))
    · exact .inr (.inl d)
    exact .inr (.inr (.inr e))
  rintro ((a|b)|c|d|e)
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (.inr (.inl c)))
  · exact .inr (.inr (.inl d))
  exact .inr (.inr (.inr (.inr e)))

lemma meet_at (p : s ∈ (P.G.path e).J) (q : (P.G.path e).q s ≤ R) :
    P.N^(-(1/3:ℝ)) ≤ R ∧ (1 ≤ R ∨ Meet P R e.l e.r) := by
  refine ⟨?_,?_⟩
  · rw [←neg_div];exact ((P.G.path e).scale_lower _ p).trans q
  rcases le_total 1 R with h|h
  · exact .inl h
  by_cases k : 1 ≤ R
  · exact .inl k
  right
  refine ⟨s,p,?_⟩
  change min 1 (‖P.P.y e.l e.r s‖ + ‖P.P.v e.l e.r s‖ +
    Real.sqrt (((A.n:ℝ) * ‖P.P.y e.l e.r s‖)⁻¹)) ≤ R at q
  rw [Prod.norm_def]
  exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans ((min_le_iff.mp q).resolve_left k))

lemma bin_weight (P : Trial A) (e : Edge A.n) (j : ℕ) : P.G.wQ e j ≤ P.G.w e := by
  let := (P.G.extra e).ω.finite
  exact measureReal_mono (subset_univ _)

lemma secondary (he : P.q = qChoice bg err h₀)
    (l : Real.log P.N ≤ allowance bg A.n) (a : P.N^(-P.L.a) ≤ P.G.DQ e j₀)
    (b : dyad j₀ ≤ P.N^(-P.L.sigma)) : P.N^(P.L.sigma/2) ≤ P.G.wQ e j₀ := by
  have z : (P.G.path e).Z ≤ allowance bg A.n := by
    have u := (P.G.path e).cost_one
    exact (mul_le_of_le_one_left (Real.log_nonneg P.one) u).trans l
  have nz : 0 < P.G.wQ e j₀ :=
    (P.G.extra e).shell_positive (.inr ((Real.rpow_pos_of_pos P.nn _).trans_le a))
  have v := (a.trans ((P.G.extra e).shell_dom j₀)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul z b (dyad_pos j₀).le (Real.rpow_nonneg P.nn.le _)) nz.le)
  apply le_of_mul_le_mul_left _ (show 0 < allowance bg A.n * P.N^(-P.L.sigma) from
    mul_pos (Real.rpow_pos_of_pos P.nn _) (Real.rpow_pos_of_pos P.nn _))
  refine le_trans ?_ v
  change P.N^nu bg * P.N^(-P.L.sigma) * _ ≤ _
  rw [←Real.rpow_add P.nn,←Real.rpow_add P.nn]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  have f : P.L = testParams bg := by rw [Trial.L,he];rfl
  rw [f,test_a]
  change nu bg + -(lam bg / 100) + lam bg / 100 / 2 ≤ _
  unfold nu;linarith only [lam_pos bg]


end
end NewtonI.Speed


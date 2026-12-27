import NewtonI.Speed.Charge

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

def wide (bg : Background) (N M ρ : ℝ) := 10*amp bg*width bg N M ρ
lemma wide_le (P : Trial A) (bg : Background) (M ρ : ℝ) : width bg P.N M ρ ≤ wide bg P.N M ρ :=
  le_mul_of_one_le_left (width_pos P).le (by linarith only [amp_one bg])

lemma wide_pos (P : Trial A) : 0 < wide bg P.N M ρ :=
  (width_pos P).trans_le (wide_le P _ _ _)

def ballBill (bg : Background) :=
  ENNReal.ofReal (257*unitBallVolumeR3*(diamCost bg*(10*amp bg))^2)

def coefficient (bg : Background) (a : ℝ) :=
  max 1 (ENNReal.ofReal (bg.T - -a) * ballBill bg)
def margin (bg : Background) (M ρ : ℝ) := -1+M+ρ+308*nu bg

def fixedFee (ch : FixedChoice bg err h₀) (a C₀ : ℝ) :=
  boxFee bg h₀ C₀ * (coefficient bg a * bundle ch a)

lemma bill_eq (p : 0 < (n:ℝ)) :
    power n (300*nu bg) * ENNReal.ofReal (bg.T - -a) *
       ENNReal.ofReal (257*unitBallVolumeR3*(diamCost bg*wide bg n M ρ)^2) =
      (ENNReal.ofReal (bg.T - -a) * ballBill bg) * power n (margin bg M ρ) := by
  have u := unitBallVolumeR3_nonneg
  rw [wide,←mul_assoc (diamCost _),mul_pow,←mul_assoc,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 257*unitBallVolumeR3*(diamCost bg*(10*amp bg))^2),
    width,←Real.rpow_mul_natCast p.le]
  rw [show margin bg M ρ = 300*nu bg + (-1/2+(M+ρ)/2+4*nu bg)*(↑(2:ℕ):ℝ) by
    unfold margin;push_cast;ring,power_plus p]
  unfold ballBill power
  ac_rfl

lemma fixedFee_fin (ch : FixedChoice bg err h₀) (a C₀ : ℝ) : fixedFee ch a C₀ ≠ ⊤ :=
  ENNReal.mul_ne_top (box_fee_lt bg h₀ C₀)
    (ENNReal.mul_ne_top (max_lt ENNReal.one_lt_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).lt_top).ne
      (bundle_fin ch a))

lemma fixedFee_eventual (ch : FixedChoice bg err h₀) (a C₀ : ℝ) :
    ∀ᶠ n : ℕ in atTop, fixedFee ch a C₀ ≤ power n (seedTau bg) := by
  filter_upwards [((tendsto_rpow_atTop (seedTau_pos bg)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (fixedFee ch a C₀).toReal] with n h
  exact (ENNReal.ofReal_toReal (fixedFee_fin ch a C₀)).ge.trans (ENNReal.ofReal_le_ofReal h)

variable (sheet : Sheet Q ch Mp C₀ a t)
include sheet

lemma Sheet.total (p : 1/3 ≤ M+ρ) (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg)
    (ms : MeasurableSet S) (inside : ∀ y ∈ S, y.2 ∈ box bg h₀ C₀ A.n)
    (dp : height t u ≤ height t v) (ne : u ≠ v)
    (h : Clear t → Admits A (wide bg Q.N M ρ) tm u v S) :
    localLaw Q ch a t S ≤ fixedFee ch a C₀ * power A.n (3*dg bg err/2 + margin bg M ρ) := by
  have n : 0 < (A.n:ℝ) := Q.nn
  have k (z : PhasePoint) :
      Measure.pi (law Q ch a t) {b | (b,z) ∈ S} ≤
        coefficient bg a * power A.n (margin bg M ρ) * bundle ch a := by
    by_cases y : Clear t
    · refine (sheet.sliced size ms z y (wide_pos Q) dp ne (h y)).trans ?_
      rw [show Q.N = (A.n:ℝ) from rfl,bill_eq n]
      exact mul_le_mul_left (mul_le_mul_left (le_max_right ..) _) _
    unfold Clear at y
    push Not at y
    obtain ⟨i,pin⟩ := y
    apply sheet.point size ms z i
    intro g
    exact (measure_mono (subset_univ _)).trans
      (((sheet.slow pin).trans (power_le Q.one (by unfold margin;linarith only [p,nu_pos bg]))).trans
       (le_mul_of_one_le_left' (le_max_left ..)))
  refine (sheet.root ms inside k).trans_eq ?_
  rw [power_plus n,fixedFee]
  ac_rfl


end
end NewtonI.Speed


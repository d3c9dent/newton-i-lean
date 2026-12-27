import NewtonI.Fan.Support
import NewtonI.Fan.Classes
import NewtonI.Net.Joint
import NewtonI.Outreach.Estimate

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix Occupation Net
open scoped Classical
set_option maxRecDepth 3800
variable {A : Cover.Family} {B : NewtonExtended} {q : Settings} {n : ℕ} {t u p d U C D G L r b s : ℝ}

abbrev width (n : ℕ) := (n:ℝ)^gamma0
abbrev closeCost (R : ℝ) := 40*R^6

def Cells (X : ℝ → PhasePoint) (s R b : ℝ) :=
  ∀ q ∈ Icc (Real.sqrt b) 1, ∃ (n : ℕ) (l r : Fin n → ℝ), (n : ℝ) ≤ (2+R)/q ∧
    (∀ a, Icc (l a) (r a) ⊆ Icc 0 s ∧ l a ≤ r a ∧ r a-l a ≤ q ∧
      ∀ t ∈ Icc (l a) (r a), ∀ u ∈ Icc (l a) (r a), ‖(X u).2-(X t).2‖ ≤ 3*q) ∧
    ∀ t ∈ Icc 0 s, ∃ a, t ∈ Icc (l a) (r a)

structure Endpoint (X : ℝ → PhasePoint) (s R b : ℝ) : Prop where
  continuous : Continuous X
  bounded : ∀ t ∈ Icc 0 s, ‖(X t).1‖ ≤ R ∧ ‖(X t).2‖ ≤ R
  increment : ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s, (X u).1 - (X t).1 = ∫ v in t..u, (X v).2
  cells : Cells X s R b

lemma Endpoint.lip {X : ℝ → PhasePoint} (e : Endpoint X s r b)
    (t : ℝ) (ht : t ∈ Icc 0 s) (u : ℝ) (hu : u ∈ Icc 0 s) :
    ‖(X u).1 - (X t).1‖ ≤ r*|u-t| := by
  rw [e.increment _ ht _ hu]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ h =>
    (e.bounded _ (uIcc_subset_Icc ht hu (uIoc_subset_uIcc h))).2)

structure Entry (B : NewtonExtended) (n : ℕ) where
  time : ℝ
  htime : time ∈ Icc 0 B.T
  left : ℝ → PhasePoint
  right : ℝ → PhasePoint
  separate : Prop
  hl : Endpoint left time (width n) (fanScale n)
  hr : Endpoint right time (width n) (fanScale n)
  close : separate → ∀ lam ∈ Icc (fanScale n) 1,
    BTest (Icc 0 time) (fanScale n) lam (fun t => (left t).1) (fun t => (right t).1) ≤
      ENNReal.ofReal (closeCost (width n)*(n:ℝ)^(1/3:ℝ)/fanScale n)

def Entry.valid (e : Entry B n) (a : FanCandidate n) := e.separate ∨ 3 ≤ a.walk.nEdge

def diam (R : ℝ) := max 10 (2*R)
def testRadius (B : NewtonExtended) (R : ℝ) := 2*(diam R + 3 + B.Emax)
def smallCells (B : NewtonExtended) (R : ℝ) :=
  3*(2+R)*(B.Cf*((4*Real.pi/3)^2)*(testRadius B R)^6)
def largeCells (B : NewtonExtended) (R : ℝ) :=
  3*(B.Cf*unitBallVolumeR3^2*(testRadius B R)^6)
def shortPrice (B : NewtonExtended) (R : ℝ) :=
  300*smallCells B R*(max 1 (smallCells B R+largeCells B R))^298
def longPrice (B : NewtonExtended) (R : ℝ) :=
  (2+closeCost R) * ∑ k ∈ Finset.range 300, B.C_path (testRadius B R) R R k


end
end NewtonI.Fan

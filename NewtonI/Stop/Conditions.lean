import NewtonI.Stop.Control
import NewtonI.Start.Paper

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin NewtonI.Tree
open Coarse.Single
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
open Pair Weights Passage

def IntervalHit (P : Trial A) (L : LocalTestParams) (e : Edge A.n) :=
  ∃ a b, -P.P.a.a ≤ a ∧ a ≤ b ∧ b ≤ A.T ∧ b-a ≤ P.G.H L ∧
    P.N^(-(1/3:ℝ)+L.nu) ≤ P.G.Q e ∧ P.G.testLevel L e ≤ (P.G.μ e).real (Icc a b) ∧
    P.N^(-10*L.chi) ≤ P.G.totalD e (Icc a b)

def CycleHit (P : Trial A) (k : ℕ) (a b : ℝ) :=
  Sync.Test (· ≤ ·) ⊤ P.eventQ P.eventW k (P.N^(-a)) (P.N^b) (P.N^(-2*a))

def NoPin (P : Trial A) (bg : Physical.Background) :=
  ∀ i ≤ Gcut bg, ∀ j < Pins.Powers.count (Gcut bg),
    ¬ CycleHit P (Sync.size (Gcut bg) (pinB bg i j)) (pinA bg i j) (pinB bg i j)

structure NoGraph (P : Trial A) (ch : FixedChoice bg err h₀) : Prop where
  localClear : P.localClear
  interval : ∀ i ≤ Gcut bg, ∀ e, ¬ IntervalHit P (pinParam bg i) e
  loop : ¬ CycleHit P (kCyc bg) (aCyc bg) (bCyc bg)
  group : NoPin P bg
  rank : P.rankClear (ranks bg err h₀) ch.c ch.B
  stars : P.starClear (ranks bg err h₀) ch.c ch.B (alpha bg) (xi bg err)

def Smooth (P : Trial A) :=
  ∀ i, ∀ t ∈ P.P.J, ‖P.P.smooth i (P.maskAt i) t‖ < allowance A.n P.q.γ P.q.C₁ t
def Impulses (P : Trial A) :=
  (∀ e, P.P.I e.l e.r < A.b^100*Real.sqrt ((P.G.path e).Z*P.G.w e/P.N)) ∧
  ∀ e, ¬ P.P.tiny e → P.P.I e.l e.r < A.b^100*P.G.Q e
def DepthClear (P : Trial A) :=
  ∀ e, ¬ P.P.tiny e → (P.G.path e).φ (P.G.w e) * P.G.θ e < P.N^P.q.df
def sumCost (P : Trial A) (C₀ : ℝ) := ∑ e, P.penalty C₀ e
def TotalClear (P : Trial A) (C₀ d : ℝ) := sumCost P C₀ < d*Real.log P.N

/-- The extra binary-radius threshold is redundant. The comparison with
the tracked chart uses only the weak tests here and gives strict separation. -/
structure Safe (P : Trial A) (ch : FixedChoice bg err h₀) (C₀ : ℝ) : Prop
    extends NoGraph P ch where
  smooth : Smooth P
  impulses : Impulses P
  depth : DepthClear P
  total : TotalClear P C₀ (dg bg err)

def Prior (P : Trial A) (ch : FixedChoice bg err h₀) (C₀ : ℝ) :=
  ∀ t ∈ Ico 0 P.P.s, Safe (P.earlier t) ch C₀

structure Usable (P : Trial A) (ch : FixedChoice bg err h₀)
    (C₀ C : ℝ) : Prop extends PrefixOK P ch C₀ where
  pin : ∀ i ≤ Gcut bg, P.G.Tests (pinParam bg i)
  groups : P.pinCycles bg
  bulk : P.BulkBounds (armPower ch.c) C
  sep : ∀ e, P.P.tiny e → ∀ t ∈ P.P.J, A.S < P.P.r e.l e.r t*A.b^20
  small : P.smallTrees (k1 bg err) (dTree bg err)
  fanTree : FanExtendedTree P.w P.ws (P.N^(2:ℝ))
  endRank : P.Terminal (ranks bg err h₀) ch.c ch.B

lemma graph_zero {F : NewtonBackground} (z : P.P.s = 0)
    (start : P.P.x ∈ Start.Admitted F bg err ch.A₀ A.n)
    (q : P.q = qChoice bg err h₀) (a : P.P.a.A₀ = ch.A₀) :
    NoGraph P ch := by
  have r := Start.admit_at_zero start z q a
  refine ⟨r.localClear,?_,r.cycles ?_ ?_ _ _,?_,r.ranks _ _,r.stars _ _⟩
  · rintro i _ e ⟨l,u,_,_,_,_,_,_,w⟩
    rw [Start.zero_total P z] at w
    exact (Real.rpow_pos_of_pos P.nn _).not_ge w
  · have l := lam_small bg
    norm_num at l
    linarith only [aCyc_lt_b bg,bCyc_lt bg,l]
  · exact (min_le_right ..).trans (min_le_left ..)
  intro i hi j hj
  obtain ⟨_,d,c,_⟩ := (pinLimits bg).tests i hi j hj
  exact r.cycles (d.le.trans (Count.small_alpha bg))
    ((min_le_right ..).trans ((min_le_right ..).trans c)) _ _

end
end NewtonI.Stop

import NewtonI.Speed.Row
import CoulombR3.Section3.SpeedActual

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
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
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

def Drift (P : Trial A) (J : Full A.n) (W : ℝ) :=
  ∀ i ∈ J.verts, ∀ s ∈ P.P.J, ‖Restore.dev P i s‖ ≤ 2 * W

lemma drift (m : Physical.Matches bg A A.n) (cal : Calibrated ch Mp C₀ a A.n)
    (pic : Picture P ch Mp C₀ C a t d r tm z) (peak : Maximal P (subgraph t) M)
    (w : 3/10 ≤ M) (w₁ : seedEta bg ≤ M) (pos : 0 ≤ ρ) :
    Drift P (subgraph t) (width bg P.N M ρ) := by
  have a := pic.seen.ready
  have d := cal.room 0 (Nat.zero_le _) m P a.choice
  intro i hi s hs
  exact (bounded_row M a.stop hs (peak.row pic.guard.2.1 w₁ hi)).trans (row_cost w pos P d)

def amp (bg : Background) := Real.exp (1+bg.H)
lemma amp_one (bg : Background) : 1 ≤ amp bg :=
  Real.one_le_exp (by linarith [bg.hH])

lemma common (m : s ∈ P.P.J) (k : s ∈ Q.P.J) : s ∈ P.commonSet Q :=
  ⟨m.1,le_min m.2 k.2⟩

lemma shift (m : Physical.Matches bg A A.n)
    (p : Drift P J W) (q : Drift Q J W) (b : 0 ≤ W)
    (i : i₀ ∈ J.verts) (j : i₁ ∈ J.verts)
    (hs : s ∈ P.commonSet Q) (hr : r₀ ∈ P.commonSet Q) :
    ‖P.P.z r₀ i₀ - Q.P.z r₀ i₁‖ ≤
     amp bg * (2*‖P.P.z s i₀ - Q.P.z s i₁‖ + 8*W) := by
  have d (t) (ht : t ∈ P.commonSet Q) : ‖PairFlow.delta P Q i₀ i₁ t‖ ≤ 4*W :=
    (norm_sub_le ..).trans ((add_le_add (p _ i _ (P.common_left Q ht))
      (q _ j _ (P.common_right Q ht))).trans_eq (by ring))
  have e := PairFlow.transfer (by positivity) i₀ i₁ d hs hr
  have l : Real.exp (Restore.rate A * |r₀-s|) ≤ amp bg := by
    apply Real.exp_le_exp.mpr
    rw [← m.2.2.1]
    exact mul_le_of_le_one_right (Restore.rate_nn A)
      (abs_le.mpr ⟨by linarith only [hs.2,hr.1,P.common_short Q],
        by linarith only [hr.2,hs.1,P.common_short Q]⟩)
  refine (le_trans (b:=PairFlow.phase P Q i₀ i₁ r₀) ?_ e).trans
    (mul_le_mul l ?_ (add_nonneg (PairFlow.phase_nn ..) (by positivity))
      (zero_le_one.trans (amp_one _)))
  · exact (Prod.norm_def _).le.trans (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
  have g := norm_fst_le (P.P.z s i₀ - Q.P.z s i₁)
  have h := norm_snd_le (P.P.z s i₀ - Q.P.z s i₁)
  exact (add_le_add (add_le_add g h) le_rfl).trans_eq (by ring)


end
end NewtonI.Speed

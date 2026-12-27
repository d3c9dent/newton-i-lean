import NewtonI.Tree.Profile
import CoulombR3.Section3.VolumeLawControl
import CoulombR3.Section3.VolumeCompare

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
variable {e f : Edge A.n} {t : ℝ}
open Weights

variable {F : PriceData} {D : ℝ → ℝ} {a : ℝ} {j₀ : RoughPin}
open PriceData
variable {u₁ : R3} {r₀ : ℝ}
variable {j : RoughPin} {J : Set ℝ} {z₂ : PhasePoint} {k : ℕ}
open MeasureTheory
variable {M : ℝ}
open TreeVolume

def ceilingR (F : PriceData) := F.R + F.b^2
def floorCoeff (F : PriceData) := (F.N^F.δ)⁻¹
def boost (F : PriceData) (M : ℝ) := (1 + F.b)*(1 + M)

lemma boost_pos (h : F.Sound) (g : 0 ≤ M) : 0 < boost F M := by
  have b := h.large
  unfold boost
  have := zero_le_one.trans b
  positivity

lemma ceilingR_one (h : F.Sound) : 1 ≤ ceilingR F :=
  h.radius.trans (le_add_of_nonneg_right (sq_nonneg _))

lemma floor_eq (F : PriceData) : floorCoeff F / F.N = F.floorR := by
  simp [floorCoeff,floorR,lowerR,div_eq_mul_inv,mul_comm]

lemma wider_phase (h : F.Sound) (g : F.window z₂) :
    z₂ ∈ FreePin.phase F.N (floorCoeff F) (ceilingR F) := by
  have := zero_le_one.trans h.radius
  exact ⟨(floor_eq F).le.trans g.1,g.2.1.trans (le_add_of_nonneg_right (sq_nonneg _)),
    g.2.2.trans (le_add_of_nonneg_left this)⟩

lemma kernel_cap (h : F.Sound) (u : R3) : F.kernelV u ≤ 1 + F.b := by
  refine (div_le_self (zero_le_one.trans (lift_nn h _))
    (one_le_pow₀ (by simp : 1 ≤ 1+‖u‖))).trans ?_
  unfold PriceData.lift
  apply add_le_add le_rfl
  split
  · exact h.cost
  exact zero_le_one.trans h.large

lemma compare_before (h : F.Sound) (g : 0 ≤ M) (j : RoughPin) :
    F.minus j ≤ ENNReal.ofReal (boost F M) *
      before F.N (floorCoeff F) (ceilingR F) F.a j := by
  by_cases u : F.inNeg j
  · have y := wider_phase h u.1
    rw [PriceData.minus,indicator_of_mem (show j ∈ Set.ofPred F.inNeg from u),
      before,ite_eq_left ⟨y,u.2⟩,← ENNReal.ofReal_mul (boost_pos h g).le]
    apply ENNReal.ofReal_le_ofReal
    have a := h.back
    have b := SoundNp h
    apply mul_le_mul_of_nonneg_right ((kernel_cap h _).trans ?_)
    · unfold TreeVolume.start FreePin.initial FreePin.b FreePin.q; positivity
    exact le_mul_of_one_le_right (by linarith [h.large]) (le_add_of_nonneg_right g)
  rw [PriceData.minus,indicator_of_notMem (show j ∉ Set.ofPred F.inNeg from u)]
  exact bot_le

lemma compare_after (h : F.Sound) (g : 0 ≤ M) (j : RoughPin)
    (hh : ∀ t ∈ Ioc 0 F.T, 0 ≤ D t ∧ D t ≤ M) :
    F.plus D j ≤ ENNReal.ofReal (boost F M) *
      after F.N (floorCoeff F) (ceilingR F) F.len F.T j := by
  by_cases u : F.inPos j
  · have y := wider_phase h u.1
    rw [PriceData.plus,indicator_of_mem (show j ∈ Set.ofPred F.inPos from u),
      after,ite_eq_left ⟨y,u.2⟩,← ENNReal.ofReal_mul (boost_pos h g).le]
    apply ENNReal.ofReal_le_ofReal
    have a := len_pos h
    have b := SoundNp h
    have d₀ := (hh j.1 u.2).1
    have q : 0 ≤ FreePin.W F.N ‖j.2.1‖ ‖j.2.2‖ := by unfold FreePin.W FreePin.q; positivity
    have o₀ : 0 ≤ F.len⁻¹ * (‖j.2.1‖^2)⁻¹ := by positivity
    rw [boost,mul_assoc]
    apply mul_le_mul (kernel_cap h _) _ (by unfold debit;positivity) (by linarith [h.large])
    rw [debit,out,mul_add]
    exact add_le_add (le_mul_of_one_le_left o₀ (le_add_of_nonneg_right g))
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hh _ u.2).2) q)
  rw [PriceData.plus,indicator_of_notMem (show j ∉ Set.ofPred F.inPos from u)]
  exact bot_le

lemma compare_free (h : F.Sound) (g : 0 ≤ M)
    (hh : ∀ t ∈ Ioc 0 F.T, 0 ≤ D t ∧ D t ≤ M) (j : RoughPin) :
    F.ordinary D j ≤ ENNReal.ofReal (boost F M) *
      free F.N (floorCoeff F) (ceilingR F) F.a F.T F.A₀ j := by
  rw [PriceData.ordinary,free_split,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    mul_left_comm,add_comm (F.minus j),mul_add (ENNReal.ofReal (boost F M))]
  exact mul_le_mul_right (add_le_add (compare_after h g j hh) (compare_before h g j)) _

lemma ordinary_turn (F : PriceData) (D : ℝ → ℝ) (g : Rotation.SO) (j : RoughPin) :
    F.ordinary D (turn g j) = F.ordinary D j := by
  simp only [PriceData.ordinary,PriceData.minus,PriceData.plus,indicator,Set.mem_ofPred_eq,
    inNeg,inPos,PriceData.window,turn_pre,kernelV,debit,TreeVolume.start,band]
  simp [turn,Rotation.act,rot_norm]

end
end NewtonI.Tree

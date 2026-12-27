import NewtonI.Tree.Compare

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

def roughCost (F : PriceData) (M : ℝ) := boost F M *
  (FreePin.Cden (floorCoeff F) (ceilingR F) F.a F.T F.A₀ * Real.log F.N ^ 3)

lemma rough_control (h : F.Sound) {W : ℝ} (hw : 0 ≤ W) (p : PaidProfile F.T W D)
    (g : 0 ≤ M) (hD : ∀ t ∈ Ioc 0 F.T, D t ≤ M) :
    Control F.a F.T (ceilingR F) (constantFee F.R F.T W / F.A₀)
      (roughCost F M) (volume.withDensity (F.ordinary D)) := by
  refine ⟨ordinary_total h hw p,?_,invariant (F.ordinary_meas p.meas) (ordinary_turn F D)⟩
  have cp : 0 < floorCoeff F := inv_pos.mpr (Real.rpow_pos_of_pos (SoundNp h) _)
  obtain ⟨m,pm,r⟩ := free_rough h.n cp (ceilingR_one h)
    ((floor_eq F).le.trans (floor_one h)) h.back h.short h.a0
  refine ⟨m,pm,?_⟩
  have hh := compare_free h g (D:=D) (fun t ht => ⟨p.nn t ht,hD t ht⟩)
  have j : volume.withDensity (F.ordinary D) ≤
      volume.withDensity (ENNReal.ofReal (boost F M) •
        free F.N (floorCoeff F) (ceilingR F) F.a F.T F.A₀) :=
    withDensity_mono (Eventually.of_forall hh)
  rw [withDensity_smul _ (free_meas ..)] at j
  apply j.trans
  rw [roughCost,ENNReal.ofReal_mul (boost_pos h g).le,←smul_smul]
  intro U
  exact mul_le_mul_right (r U) _

def capD (A : Cover.Family) := 32*A.b^(2*Physical.Prefix.profilePower A)
lemma capD_pos (A : Cover.Family) : 0 < capD A := by
  unfold capD; have := A.bp; positivity
lemma bonus_upper (Q : Trial A) (e : Edge A.n) (t : ℝ) (ht : t ∈ Ioc 0 A.T) :
    bonus Q e t ≤ capD A := by
  rw [bonus,indicator_of_mem ht]
  have h : (Q.G.extra e).B t ≤ 2*A.b^(2*Physical.Prefix.profilePower A) := by
    change (∑ f ∈ (Q.P.adjacentBinary e).attach, (Q.P.profile Q.init e f).Ω t ^ 2) ≤ _
    calc
      _ ≤ ∑ _ ∈ (Q.P.adjacentBinary e).attach, (A.b^Physical.Prefix.profilePower A)^2 :=
        Finset.sum_le_sum fun f _ => pow_le_pow_left₀
          (zero_le_one.trans ((Q.P.profile Q.init e f).lower t (Ioc_subset_Icc_self ht)))
          ((Q.P.profile Q.init e f).upper t (Ioc_subset_Icc_self ht)) 2
      _ = (Q.P.adjacentBinary e).card * (A.b^Physical.Prefix.profilePower A)^2 := by simp
      _ ≤ _ := by
        rw [mul_comm 2 (Physical.Prefix.profilePower A),pow_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Q.P.matching_card Q.init e)
          (sq_nonneg _)
  unfold capD
  linarith only [h]

lemma physical_rough (h : F.Sound) (t : F.T = A.T) (Q : Trial A) (e : Edge A.n) :
    Control F.a F.T (ceilingR F)
      (constantFee F.R F.T (32*Physical.Prefix.profileConst A) / F.A₀)
      (roughCost F (capD A)) (volume.withDensity (F.ordinary (bonus Q e))) := by
  have hm : 0 ≤ Physical.Prefix.profileConst A := zero_le_one.trans (Binary.constant_one ..)
  exact rough_control h (by positivity) (t.symm ▸ profile_fee Q e) (capD_pos A).le
    (fun u hu => bonus_upper Q e u (by rwa [←t]))

end
end NewtonI.Tree

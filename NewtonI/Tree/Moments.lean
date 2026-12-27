import NewtonI.Tree.Rates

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

lemma SoundN (h : F.Sound) : 1 ≤ F.N := by linarith [h.n]

lemma SoundNp (h : F.Sound) : 0 < F.N := zero_lt_one.trans_le (SoundN h)

lemma lift_nn (h : F.Sound) (s : ℝ) : 1 ≤ F.lift s := by
  unfold PriceData.lift
  have := SoundNp h
  split <;> exact le_add_of_nonneg_right (by positivity)

lemma lift_sqrt (h : F.Sound) {s : ℝ} (hs : 0 < s) :
    F.lift s ≤ 1 + (Real.sqrt s)⁻¹ := by
  unfold PriceData.lift
  split
  next hh =>
    have u := inv_anti₀ (Real.sqrt_pos.mpr hs) (Real.sqrt_le_sqrt hh)
    apply add_le_add le_rfl
    apply le_trans _ u
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (SoundNp h).le,←Real.rpow_neg (SoundNp h).le]
    exact Real.rpow_le_rpow_of_exponent_le (SoundN h) (by linarith [h.rate])
  exact add_le_add le_rfl (by positivity)

def fastMajor (u : R3) : ℝ := 2 * (1 + ‖u‖)^(-(8:ℝ))
def slowMajor (u : R3) : ℝ := 2 * ‖u‖^(-(5/2:ℝ))

def velocityMajor (u : R3) := (Metric.ball 0 1).indicator slowMajor u + fastMajor u

lemma velocityMajor_meas : Measurable velocityMajor :=
  ((show Measurable slowMajor by unfold slowMajor; fun_prop).indicator measurableSet_ball).add
    (show Measurable fastMajor by unfold fastMajor; fun_prop)

lemma velocityMajor_int : Integrable velocityMajor := by
  have ini : IntegrableOn slowMajor (Metric.ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (C:=2) (α:=5/2)
    · norm_num [R3]
    · filter_upwards with u
      rw [slowMajor,Real.norm_of_nonneg (by positivity)]
    · exact (show Measurable slowMajor by unfold slowMajor; fun_prop).aestronglyMeasurable
    · simp [R3]
  have out : Integrable fastMajor :=
    (integrable_one_add_norm (r:=8) (E:=R3) (by norm_num [R3])).const_mul 2
  exact ((integrable_indicator_iff measurableSet_ball).mpr ini).add out

def velocityInt : ℝ := (∫⁻ u, ENNReal.ofReal (velocityMajor u)).toReal
lemma velocityInt_eq : ENNReal.ofReal velocityInt = ∫⁻ u, ENNReal.ofReal (velocityMajor u) :=
  ENNReal.ofReal_toReal velocityMajor_int.lintegral_lt_top.ne

lemma kernel_nonneg (h : F.Sound) (u : R3) : 0 ≤ F.kernelV u :=
  div_nonneg (zero_le_one.trans (lift_nn h _)) (by positivity)

lemma kernel_sq (h : F.Sound) (hr : 0 < r₀) (hu : u₁ ≠ 0) :
    F.kernelV u₁ * (FreePin.q F.N r₀ ‖u₁‖ ^ 2)⁻¹ ≤ velocityMajor u₁ := by
  have a := norm_pos_iff.mpr hu
  have c := lift_sqrt h a
  have b := Real.sqrt_pos.mpr a
  unfold velocityMajor
  rcases lt_or_ge ‖u₁‖ 1 with v|v
  · rw [indicator_of_mem (show u₁ ∈ Metric.ball 0 1 by simpa using v)]
    apply le_trans _ (le_add_of_nonneg_right (by unfold fastMajor;positivity))
    have f := FreePin.velocity_sq (N:=F.N) hr a le_rfl v.le
    rw [one_pow,one_mul] at f
    have g : F.kernelV u₁ ≤ 2 * (Real.sqrt ‖u₁‖)⁻¹ := by
      have z := (one_le_inv₀ b).mpr (Real.sqrt_le_one.mpr v.le)
      exact (div_le_self (zero_le_one.trans (lift_nn h _))
        (one_le_pow₀ (le_add_of_nonneg_right a.le))).trans (by linarith)
    refine (mul_le_mul g f (by positivity) (by positivity)).trans_eq ?_
    rw [slowMajor,mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_neg a.le,← Real.rpow_two,
      ← Real.rpow_neg a.le,←Real.rpow_add a]
    norm_num
  rw [indicator_of_notMem (show u₁ ∉ Metric.ball 0 1 by simpa using v.not_gt),zero_add]
  have j : 1 ≤ r₀ + ‖u₁‖ + (Real.sqrt (F.N*r₀))⁻¹ := by
    linarith [inv_nonneg.mpr (Real.sqrt_nonneg (F.N*r₀))]
  rw [FreePin.q,min_eq_left j,one_pow,inv_one,mul_one,fastMajor,Real.rpow_neg (by positivity),
    show (1+‖u₁‖)^(8:ℝ) = (1+‖u₁‖)^8 by norm_cast,←div_eq_mul_inv]
  have z := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr v)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma kernel_le (h : F.Sound) (hu : u₁ ≠ 0) :
    F.kernelV u₁ ≤ velocityMajor u₁ := by
  obtain ⟨hq,h1,_⟩ := FreePin.q_bounds (N:=F.N) (show (0:ℝ) < 1 by exact zero_lt_one)
    (norm_nonneg u₁) (le_max_left 1 ‖u₁‖) (le_max_right _ _)
  exact (le_mul_of_one_le_right (kernel_nonneg h u₁)
    ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ hq.le h1 (n:=2)))).trans
      (kernel_sq h zero_lt_one hu)

end
end NewtonI.Tree


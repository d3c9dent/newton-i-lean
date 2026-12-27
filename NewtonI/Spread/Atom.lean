-- Adapted from CoulombR3/Section3/SpreadAtom.lean for Newton-I §8.7.
import NewtonI.Spread.Tree
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} {L : RoughSpatialField}
  {data : RoughFieldData B.Tbar B.T}
  {T R a A d b C r u s D₁ p q t W U Q : ℝ} {z : PhasePoint} {j : RoughPin} {K : ℝ≥0∞}

variable {c M₁ : ℝ} {ρ : RoughPin → ℝ≥0∞}

abbrev PairBin (N : ℝ) := Bin N × Bin N
def px (i : PairBin N) : ℝ := bin N i.1
def qx (i : PairBin N) : ℝ := bin N i.2

variable {H : ℝ} {price : ℝ≥0∞}

lemma Point.choose (m : Point N R H p q j price) (h : 1 ≤ N) (r : 1 ≤ R)
    (u : 2*tall R ≤ C) :
    ∃ i : PairBin N, Valid C (px i) (qx i) ∧ px i ≤ p ∧ p ≤ 2*px i ∧ qx i ≤ q ∧ q ≤ 2*qx i := by
  obtain ⟨s,a,b⟩ := locate h m.pos
  obtain ⟨t,d,e⟩ := locate h m.vel
  have f : 2*(R+4) ≤ C := by unfold tall at u; nlinarith
  have g : 0 < N := zero_lt_one.trans_le h
  have k := bin_pos g t
  refine ⟨(s,t),⟨bin_pos g s,k,a.trans (m.order.trans ?_),d.trans (m.cap.trans (by linarith))⟩,a,b,d,e⟩
  refine (mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ R+4)).trans ?_
  rw [←mul_assoc,mul_comm (R+4) 2]
  exact mul_le_mul_of_nonneg_right f k.le

lemma Point.atomize (m : Point N R H p q j price) (h : 1 ≤ N)
    (r : 1 ≤ R) (s : 0 ≤ H) (u : 2*tall R ≤ C) :
    ∃ i : PairBin N, Valid C (px i) (qx i) ∧
      price ≤ ENNReal.ofReal H * atom C (px i) (qx i) j.2 := by
  obtain ⟨i,v,w,t,a,b⟩ := Point.choose m h r u
  have f : 2*(R+4) ≤ C := by unfold tall at u; nlinarith
  have g (x y : ℝ) (e : x ≤ 2*y) (z : 0 < y) : (R+4)*x ≤ C*y :=
    (mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ R+4)).trans (by
      rw [←mul_assoc,mul_comm (R+4) 2]; exact mul_le_mul_of_nonneg_right f z.le)
  obtain ⟨c,d⟩ := CoulombR3.Section3.Lag.box_mem.mp m.box
  have l := CoulombR3.Section3.Lag.box_mem.mpr ⟨c.trans (g _ _ t v.left),d.trans (g _ _ b v.right)⟩
  refine ⟨i,v,m.bound.trans ?_⟩
  rw [atom,indicator_of_mem l,← ENNReal.ofReal_mul s,←div_eq_mul_inv]
  apply ENNReal.ofReal_le_ofReal
  have i₁ := v.left
  have i₂ := v.right
  have := i₁.trans_le w
  gcongr

end
end NewtonI.Spread


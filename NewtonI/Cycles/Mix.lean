import NewtonI.Cycles.Layer
import NewtonI.Cycles.Matching

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Sync SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {l : PairId A.n}
variable {ζ a b δ : ℝ} {r g : ℕ} {G : SimpleGraph (Fin A.n)} {D H : G.Subgraph}

open Words Focus

variable (S : Trial A) {k c : ℝ}

def extraConst (k : ℝ) := 2*k*base k*((2:ℝ)^Focus.power k)^2
def mixPower (p : ℕ) := 104+31*Settings.power p

lemma K_cost : R.K ≤ R.C^15 := by
  have h₁ : 288 ≤ R.C^2 := by nlinarith [R.high]
  exact (mul_le_mul_of_nonneg_right h₁ (pow_nonneg R.pos_C.le 13)).trans_eq
    (pow_add R.C 2 13).symm

lemma mix_inv (hk : 0 ≤ k) (c : ℝ) :
    max 1 ((R.blockFactor S k c*R.P.a.A₀*Real.log R.N)⁻¹) ≤ R.C := by
  rw [mul_assoc]
  exact _root_.max_le R.unit_C ((inv_anti₀ R.Z_pos
    (le_mul_of_one_le_left R.Z_pos.le (R.blockFactor_one S hk c))).trans R.ready.cost)

lemma mix_prod (hk : 0 ≤ k) (hc : extraConst k ≤ A.b) (c : ℝ) :
    max 1 (2*R.mixFactor k * max 1 ((R.blockFactor S k c*R.P.a.A₀*Real.log R.N)⁻¹)) ≤
      A.b^mixPower (profilePower A) := by
  have hp := A.bp
  have hu := R.pos_C
  have hi := base_pos k
  have hj : 0 ≤ R.K := by linarith [R.sync_large]
  apply _root_.max_le (one_le_pow₀ A.b1)
  calc
    _ ≤ 2*R.mixFactor k*R.C := mul_le_mul_of_nonneg_left (R.mix_inv S hk c)
      (mul_nonneg (by norm_num) (R.mixFactor_nn hk))
    _ = extraConst k*A.b^103*R.K^2*R.C := by unfold extraConst mixFactor coarse; ring
    _ ≤ A.b*A.b^103*(R.C^15)^2*R.C := by gcongr; exact R.K_cost
    _ = A.b^104*R.C^31 := by ring
    _ = _ := by rw [R.C_eq,mixPower,pow_add,mul_comm 31,pow_mul]

def mixExponent (p r j : ℕ) := 1 + mixPower p * (2*r*j)

lemma mix_total (hk : 0 ≤ k) (hc : extraConst k ≤ A.b) (c : ℝ) (r j : ℕ) :
    2*(max 1 A.T)^r * mixCost (2*R.mixFactor k) (R.blockFactor S k c)
      R.P.a.A₀ (Real.log R.N) r j ≤ R.N^(R.q.κ*(mixExponent (profilePower A) r j:ℝ)) := by
  have ht : A.T ≤ 1 := by change A.D.B.T ≤ 1; linarith [A.short]
  have he : R.N^(R.q.κ*(mixExponent (profilePower A) r j:ℝ)) = A.b^mixExponent (profilePower A) r j := by
    rw [Real.rpow_mul R.nn.le,Real.rpow_natCast]
    exact congrArg (fun z : ℝ => z^mixExponent (profilePower A) r j) R.scale.symm
  rw [he,max_eq_left ht,one_pow,mul_one,mixExponent,pow_add,pow_one,pow_mul,mixCost]
  exact mul_le_mul A.large (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    (R.mix_prod S hk hc c) _) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) A.bp.le

end
end NewtonI.Physical.Trial

import NewtonI.Rough.Pack
import CoulombR3.Section2.RoughEdges

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

variable {N x a b c d y z w p q k T R K P C D : ℝ} {i j l : ℕ}

def cap (N : ℝ) := N ^ ((1:ℝ)/100000000)
def double : ℝ := 2 * roughD0

structure Large (N x : ℝ) : Prop where
  sample : Real.exp 1 ≤ N
  num : 10000000 ≤ x
  power : x^10000 ≤ N ^ ((1:ℝ)/6000)

lemma cap_grows : Tendsto cap atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100000000)

lemma budget : ∀ᶠ N : ℝ in atTop, Large N (cap N) := by
  filter_upwards [eventually_ge_atTop (Real.exp 1),cap_grows.eventually (eventually_ge_atTop 10000000)]
    with N hn hx
  have h := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hn
  refine ⟨hn,hx,?_⟩
  rw [cap,←Real.rpow_mul_natCast (zero_le_one.trans h)]
  exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

structure Cost (x : ℝ) (j : ℕ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  bound : a ≤ x^j
  big : 2 ≤ x

namespace Cost
variable (f : Cost x i a) (g : Cost x j b)
include f
lemma one : 1 ≤ x := by linarith only [f.big]
lemma pos : 0 < x := zero_lt_one.trans_le f.one
lemma up (h : i ≤ j) : Cost x j a :=
  ⟨f.nonneg,f.bound.trans (pow_le_pow_right₀ f.one h),f.big⟩
lemma pow (j : ℕ) : Cost x (i*j) (a^j) :=
  ⟨pow_nonneg f.nonneg _,(pow_le_pow_left₀ f.nonneg f.bound j).trans_eq (pow_mul ..).symm,f.big⟩
include g
lemma mul : Cost x (i+j) (a*b) :=
  ⟨mul_nonneg f.nonneg g.nonneg,
    (mul_le_mul f.bound g.bound g.nonneg (pow_nonneg f.pos.le _)).trans_eq (pow_add ..).symm,f.big⟩
lemma add : Cost x (i+j+1) (a+b) := by
  have h : a ≤ x^(i+j) := (f.up (Nat.le_add_right i j)).bound
  have t : b ≤ x^(i+j) := (g.up (Nat.le_add_left j i)).bound
  refine ⟨add_nonneg f.nonneg g.nonneg,?_,f.big⟩
  rw [pow_succ]
  linarith only [h,t,mul_le_mul_of_nonneg_left f.big (pow_nonneg f.pos.le (i+j))]
end Cost

namespace Large
variable (B : Large N x)
include B
lemma ge : 1 ≤ N := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans B.sample
lemma pos : 0 < N := zero_lt_one.trans_le B.ge
lemma two : 2 ≤ x := by linarith only [B.num]
lemma up : 1 ≤ x := by linarith only [B.two]
lemma xp : 0 < x := zero_lt_one.trans_le B.up
lemma unit (ha : 0 ≤ a) (h : a ≤ x) : Cost x 1 a :=
  ⟨ha,by simpa using h,B.two⟩
lemma fixed (ha : 0 ≤ a) (h : a ≤ 10000000) : Cost x 1 a := B.unit ha (h.trans B.num)
lemma dp : 0 < roughDelta N := Real.rpow_pos_of_pos B.pos _
lemma ds : roughDelta N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos B.ge (by norm_num)

lemma price (f : Cost x i a) (hi : i ≤ 10000) :
    a*roughDelta N ≤ roughDelta N ^ ((1:ℝ)/2) := by
  refine (mul_le_mul_of_nonneg_right ((f.up hi).bound.trans B.power) B.dp.le).trans_eq ?_
  rw [roughDelta,←Real.rpow_add B.pos,←Real.rpow_mul B.pos.le]
  congr 1; norm_num

lemma tiny (f : Cost x i a) (hi : i+1 ≤ 10000) : a*roughDelta N < 1/4 := by
  have e := B.price (f.mul (B.fixed (a:=5) (by norm_num) (by norm_num))) hi
  have d := Real.rpow_le_one B.dp.le B.ds (by norm_num : (0:ℝ)≤1/2)
  linarith only [e,d]

lemma small : roughDelta N < 1/4 := by
  simpa using B.tiny (B.fixed (a:=1) (by norm_num) (by norm_num)) (by decide)

lemma groups (r : ℕ) : (roughDelta N)^((r:ℝ)/2) ≤ N ^ (-double * r) := by
  rw [roughDelta,←Real.rpow_mul B.pos.le]
  apply Real.rpow_le_rpow_of_exponent_le B.ge
  rw [double,roughD0_eq]
  linarith only [Nat.cast_nonneg (α:=ℝ) r]
end Large

end
end NewtonI.Rough

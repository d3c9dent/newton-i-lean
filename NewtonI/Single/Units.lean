import NewtonI.Single.Weight
import NewtonI.Single.BinaryPin

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 480
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

variable {N r r' r₀ a b c y z u w v l : ℝ}
abbrev fee : ℝ := 1/1000000
abbrev TinyScale (N : ℝ) := Rough.Large N (Rough.cap N)

structure Bill (N x r : ℝ) : Prop where
  nn : 0 ≤ x
  le : x ≤ N^r
  one : 1 ≤ N
namespace Bill
variable (h : Bill N a r)
include h
lemma pos : 0 < N := zero_lt_one.trans_le h.one
lemma up (i : r ≤ r') : Bill N a r' :=
  ⟨h.nn,h.le.trans (Real.rpow_le_rpow_of_exponent_le h.one i),h.one⟩
lemma cut (i : 0 ≤ b) (k : b ≤ a) : Bill N b r := ⟨i,k.trans h.le,h.one⟩
lemma mul (k : Bill N b r') : Bill N (a*b) (r+r') :=
  ⟨mul_nonneg h.nn k.nn,(mul_le_mul h.le k.le k.nn
    (Real.rpow_nonneg h.pos.le _)).trans_eq (Real.rpow_add h.pos _ _).symm,h.one⟩
lemma pow (j : ℕ) : Bill N (a^j) (r*j) :=
  ⟨pow_nonneg h.nn _,(pow_le_pow_left₀ h.nn h.le _).trans_eq
    (Real.rpow_mul_natCast h.pos.le _ _).symm,h.one⟩
lemma unit (i : r ≤ 0) : a ≤ 1 := h.le.trans (Real.rpow_le_one_of_one_le_of_nonpos h.one i)
lemma bound (i : r ≤ r') : a ≤ N^r' := (h.up i).le
lemma add (m : TinyScale N) (k : Bill N b r') :
    Bill N (a+b) (max r r'+fee) := by
  have t : 2 ≤ N^fee := m.two.trans (Real.rpow_le_rpow_of_exponent_le m.ge (by norm_num [fee]))
  refine ⟨add_nonneg h.nn k.nn,?_,h.one⟩
  rw [Real.rpow_add h.pos]
  linarith only [h.bound (le_max_left r r'),k.bound (le_max_right r r'),
    mul_le_mul_of_nonneg_left t (Real.rpow_nonneg h.pos.le (max r r'))]
lemma norm_add {p q : R3} (m : TinyScale N) (i : ‖p‖ ≤ a) (k : Bill N ‖q‖ r') :
    Bill N ‖p+q‖ (max r r'+fee) :=
  (h.add m k).cut (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add i le_rfl))
end Bill

lemma scalar (m : TinyScale N) (h : 0 ≤ a) (k : a ≤ 10000000) : Bill N a fee :=
  ⟨h,(k.trans m.num).trans (Real.rpow_le_rpow_of_exponent_le m.ge (by norm_num [fee])),m.ge⟩

lemma mono (m : TinyScale N) (r : ℝ) : Bill N (N^r) r :=
  ⟨Real.rpow_nonneg m.pos.le _,le_rfl,m.ge⟩

lemma tool (m : TinyScale N) : Bill N (Rough.cap N) fee :=
  (mono m _).up (by norm_num [fee])

def delta (N : ℝ) := N^(-(1:ℝ)/100)
def floorU (N : ℝ) := N^(-(1:ℝ)/1000)
def thin (N : ℝ) := N^(-(7:ℝ)/1000)
def pinR (N : ℝ) := N^(-(48:ℝ)/100)

lemma normalize (m : TinyScale N) (h : r + fee ≤ r') :
    N^r < N^r' := by
  have h₁ : 1 < N := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le m.sample
  exact Real.rpow_lt_rpow_of_exponent_lt h₁ (by unfold fee at h; linarith)

end
end NewtonI.Coarse.Single

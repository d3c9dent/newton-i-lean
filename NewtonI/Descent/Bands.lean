import NewtonI.Descent.Grid

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial
variable {r u θ C₀ : ℝ} {i j : ℕ}

abbrev Band := ℕ × ℕ
def speed (v : Band) := (1/2:ℝ)^v.1
def depth (C₀ : ℝ) (v : Band) := C₀ * 2^(v.2+1)
def tilt (v : Band) := (3/2:ℝ)^(v.2+1)
def count (x : ℝ) := ⌊2*x⌋₊+1
def bands (N r : ℝ) := Finset.range (count (Real.log N)) ×ˢ Finset.range (count (r*Real.log N))
def Class (C₀ u θ : ℝ) (v : Band) : Prop :=
  speed v / 2 ≤ u ∧ u ≤ speed v ∧ depth C₀ v / 2 ≤ θ ∧ θ ≤ depth C₀ v

lemma speed_pos (v : Band) : 0 < speed v := by unfold speed; positivity
lemma depth_large (h : 2 ≤ C₀) (v : Band) : 1 ≤ depth C₀ v :=
  one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
lemma tilt_pos (v : Band) : 0 < tilt v := by unfold tilt; positivity

lemma in_count (h : (i:ℝ)*Real.log 2 ≤ a) : i ∈ Finset.range (count a) := by
  have t := Nat.cast_nonneg (α:=ℝ) i
  have u : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by nlinarith)))

lemma log_tilt (v : Band) : ((v.2:ℝ)+1)*Real.log 2 ≤ 2*Real.log (tilt v) := by
  have h := Real.log_le_log (by norm_num) (show (2:ℝ) ≤ (3/2:ℝ)^2 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  rw [tilt,Real.log_pow]
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) v.2]

lemma level_tilt (v : Band) : Real.log 2 ≤ 2*Real.log (tilt v) :=
  le_trans (le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (by simp)) (log_tilt v)

lemma gain (h : 2 ≤ C₀) (v : Band) (hu : C₀ < θ) (m : Class C₀ u θ v) :
    Real.log (θ/C₀) ≤ 2*Real.log (tilt v) := by
  have c : 0 < C₀ := by linarith
  have z : θ/C₀ ≤ 2^(v.2+1) := by
    rw [div_le_iff₀ c,mul_comm]
    exact m.2.2.2
  apply (Real.log_le_log (div_pos (c.trans hu) c) z).trans
  simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using
    (show Real.log ((2:ℝ)^(v.2+1)) ≤ _ from by
      rw [Real.log_pow]; push_cast; exact log_tilt v)

lemma find_band (hn : 1 ≤ N) (hc : 2 ≤ C₀) (h1 : N⁻¹ ≤ u) (h2 : u ≤ 1)
    (h3 : C₀ < θ) (h4 : Real.log (θ/C₀) ≤ r * Real.log N) :
    ∃ v ∈ bands N r, Class C₀ u θ v := by
  have hp : 0 < N := zero_lt_one.trans_le hn
  have cp : 0 < C₀ := by linarith
  obtain ⟨i,a,b⟩ := exists_nat_pow_near_of_lt_one ((inv_pos.mpr hp).trans_le h1) h2
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  obtain ⟨j,c,d⟩ := exists_nat_pow_near ((one_le_div cp).mpr h3.le) (by norm_num : (1:ℝ) < 2)
  refine ⟨(i,j),Finset.mem_product.mpr ⟨in_count ?_,in_count ?_⟩,?_⟩
  · have t := Real.log_le_log (inv_pos.mpr hp) (h1.trans b)
    rw [Real.log_inv,Real.log_pow,one_div,Real.log_inv] at t
    linarith only [t]
  · have t := (Real.log_le_log (by positivity) c).trans h4
    rwa [Real.log_pow] at t
  simp only [Class,speed,depth,pow_succ] at *
  exact ⟨by linarith only [a],b,by linarith only [(le_div_iff₀ cp).mp c],
    by linarith only [(div_lt_iff₀ cp).mp d]⟩

end
end NewtonI.Descent

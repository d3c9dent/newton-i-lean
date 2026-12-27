import NewtonI.Single.Slide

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
lemma duration (m : TinyScale N) (lo : N^(-(1:ℝ)/3) ≤ y) (hv : 0 ≤ v)
    (h : y * delta N ≤ N^(24*fee)*(2*pinR N + N^(2*fee)*v)) :
    y ≤ N^((11:ℝ)/1000)*v := by
  have a := scalar m (a:=2) (by norm_num) (by norm_num)
  have b := mono m (24*fee)
  have t : 2*(N^(24*fee)*(2*pinR N)) ≤ y*delta N := by
    apply le_trans _ (mul_le_mul_of_nonneg_right lo (show 0 ≤ delta N from
      Real.rpow_nonneg m.pos.le _))
    rw [delta,←Real.rpow_add m.pos]
    exact (a.mul (b.mul (a.mul (mono m (-(48:ℝ)/100))))).bound (by norm_num [fee])
  have u : 2*(N^(24*fee)*N^(2*fee)) ≤ N^((11:ℝ)/1000)*delta N := by
    rw [delta,←Real.rpow_add m.pos (11/1000:ℝ)]
    exact (a.mul (b.mul (mono m (2*fee)))).bound (by norm_num [fee])
  apply (mul_le_mul_iff_left₀ (show 0 < delta N from Real.rpow_pos_of_pos m.pos _)).mp
  have w := mul_le_mul_of_nonneg_right u hv
  linear_combination 2*h + t + w

lemma budget (m : TinyScale N) (lo : N^(-(1:ℝ)/3) ≤ y) (hv : 0 ≤ v)
    (h : y ≤ N^((11:ℝ)/1000)*v) :
    2*pinR N + N^(-(9:ℝ)/1000)*v + y*ratio N ≤ thin N*v := by
  have a := scalar m (a:=2) (by norm_num) (by norm_num)
  have b := mono m ((11:ℝ)/1000)
  have t : 2*pinR N ≤ y*ratio N := by
    apply le_trans _ (mul_le_mul_of_nonneg_right lo (show 0 ≤ ratio N from
      Real.rpow_nonneg m.pos.le _))
    rw [ratio,←Real.rpow_add m.pos]
    exact (a.mul (mono m (-(48:ℝ)/100))).bound (by norm_num [fee])
  have u : 2*(N^((11:ℝ)/1000)*ratio N) + N^(-(9:ℝ)/1000) ≤ thin N :=
    ((a.mul (b.mul (mono m (-(1:ℝ)/16)))).add m
      (mono m (-(9:ℝ)/1000))).bound (by norm_num [fee])
  linarith only [mul_le_mul_of_nonneg_right u hv,t,
    mul_le_mul_of_nonneg_right h (show 0 ≤ ratio N from Real.rpow_nonneg m.pos.le _)]

end
end NewtonI.Coarse.Single



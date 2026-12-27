import NewtonI.Physical.Members
import NewtonI.Weights.Tracked

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

namespace Prefix
variable {A : Cover.Family} (P : Prefix A) {t : ℝ} {i j k : Fin A.n}

open Binary Tube

def binaryC (L : ℝ) := rangeConst L + W L + 2
lemma binary_one (L : ℝ) : 1 ≤ binaryC L := by
  unfold binaryC rangeConst
  linarith [W_pos L,Real.sqrt_nonneg (2*energyC L)]

lemma inner_bound {b : ℝ} {w x : R3} (hb : 2 ≤ b) (h : threshold b < ‖w‖)
    (he : ‖x - w‖ ≤ Tube.radius b) : (3/2:ℝ) < ‖x‖*b^20 := by
  have hb' : 1 ≤ b := by linarith
  have hp : 0 < b := by linarith
  have h' : 2*b^20 ≤ b^100 := by
    have ha := mul_le_mul_of_nonneg_right hb (pow_pos hp 20).le
    rw [← pow_succ'] at ha
    exact ha.trans (pow_le_pow_right₀ hb' (by decide : 21 ≤ 100))
  have hd : 2*Tube.radius b ≤ (b^20)⁻¹ := by
    rw [Tube.radius,← div_eq_mul_inv,div_le_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity)]
    linarith
  rw [threshold,div_eq_mul_inv] at h
  rw [← div_lt_iff₀ (by positivity),div_eq_mul_inv (3/2:ℝ)]
  linarith only [he,h,hd,norm_sub_norm_le w x,norm_sub_rev x w]

variable {e : ℝ}
lemma proximity (hv : select i j P.x ∈ A.valid) (hc : P.Controlled i j e)
    (he : e/A.S ≤ A.δ) (ht : t ∈ P.J) :
    (P.actual i j).gap (P.ref i j) t ≤ Tube.radius A.b := by
  let M := A.model _ hv
  have h : M.b^M.p₁*M.δ 5 ≤ Tube.radius M.b := by
    rw [M.δ_step 4]
    exact (M.δ_lt 3).le.trans M.δ_small
  exact (P.tracking hv hc he ht).trans ((mul_le_mul_of_nonneg_left he
    (pow_pos A.bp _).le).trans h)

lemma scaled_r (i j : Fin A.n) (t : ℝ) : ‖(P.actual i j).y t‖ = P.r i j t / A.S :=
  norm_scale A.D.hs (P.y i j t)
lemma scaled_v (i j : Fin A.n) (t : ℝ) : ‖(P.actual i j).v t‖ = ‖P.v i j t‖ / A.S :=
  norm_scale A.D.hs (P.v i j t)

theorem separation (hv : select i j P.x ∈ A.valid) (hc : P.Controlled i j e)
    (he : e/A.S ≤ A.δ) (ht : t ∈ P.J) :
    (3/2:ℝ)*A.S < P.r i j t*A.b^20 := by
  have hh := ((P.actual i j).y_le (P.ref i j) t).trans (P.proximity hv hc he ht)
  have h := inner_bound A.large (show threshold A.b < ‖(P.ref i j).y t‖ from
    (A.survives hv).r _ (P.full ht)) hh
  rwa [P.scaled_r,div_mul_eq_mul_div,lt_div_iff₀ A.D.hs] at h

theorem outer (hv : select i j P.x ∈ A.valid) (hc : P.Controlled i j e)
    (he : e/A.S ≤ A.δ) (ht : t ∈ P.J) :
    P.r i j t + ‖P.v i j t‖ ≤ (binaryC A.D.B.L0 - 1)*A.b^10*A.S := by
  have hh := P.proximity hv hc he ht
  have hy := ((P.actual i j).y_le (P.ref i j) t).trans hh
  have hx : ‖(P.actual i j).y t‖ ≤ rangeConst A.D.B.L0*A.b :=
    (A.model _ hv).local_scale (P.full ht) hy
  have hu := ((P.actual i j).v_le (P.ref i j) t).trans hh
  have hw : ‖(P.ref i j).v t‖ ≤ W A.D.B.L0 * A.b^10 :=
    A.D.speed_before A.large A.cut hv.1 ⟨A.D.B.hT.le,le_rfl⟩
      (fun _ h => A.cut.le.trans ((A.survives hv).r _ h).le) (P.full ht)
  have hv' := norm_sub_norm_le ((P.actual i j).v t) ((P.ref i j).v t)
  rw [P.scaled_r] at hx
  rw [P.scaled_v] at hv'
  have hm : A.b ≤ A.b^10 := by simpa using pow_le_pow_right₀ A.b1 (show 1 ≤ 10 by decide)
  rw [← div_le_iff₀ A.D.hs,add_div,binaryC]
  linarith only [hx,hu,hw,hv',radius_one A.large,one_le_pow₀ A.b1 (n:=10),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ rangeConst A.D.B.L0 by unfold rangeConst; positivity)]

end Prefix

end
end NewtonI.Physical

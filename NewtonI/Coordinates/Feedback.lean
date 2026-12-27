import NewtonI.Coordinates.Control

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open Exterior Layout
variable {H : Full A.n} {T : Twin P Q}
    {D : Orbit.Path (P.commonTime Q) (Op (State A.n))} {L : Layout H.verts}
    {i : H.verts} {j : Fin A.n} {x : R3} {u t r Y ρ : ℝ}

variable (c : Control H T ρ)
include c

lemma Control.fb_point (Z : H.verts → State A.n) (ht : t ∈ P.commonSet Q)
    (h : ∀ l j, ‖pos j (Z l)‖ ≤ Y * c.X j t) :
    (∑ l : H.verts, ‖curve T.ha (T.feedback H.verts l) t (Z l)‖) ≤
      influx P Q H c.X t * Y := by
  rw [influx,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l _
  rw [at_curve T.ha _ ht,T.feedback_val,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_neg]
  have ne : l.val ≠ j := fun e => (Finset.mem_filter.mp hj).2 (e ▸ l.property)
  have b := (T.dominates _ _ ne).2 ⟨t,ht⟩
  have a := (T.block l j ⟨t,ht⟩).le_of_opNorm_le b (pos j (Z l))
  exact a.trans <| (mul_le_mul_of_nonneg_left (h l j) (P.bare_nn Q _ _)).trans_eq (by ring)

theorem Control.bill (h : ExternalRows T H.verts D) (y : L.Bound T.ha D Y) :
    L.Cost T.ha D (T.feedback H.verts) 0 ρ Y := by
  let e := fun t => influx P Q H c.X t * Y
  have ie : IntegrableOn e (P.commonSet Q) := c.int.mul_const _
  have le : (∫ t in P.commonSet Q, e t) ≤ ρ*Y := by
    unfold e; rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right c.paid y.1
  refine ⟨?_,e,ie,le,?_⟩
  · intro u hu i x hx
    rw [zero_add]
    apply le_trans _ le
    apply integral_mono_ae (mass_int _ _ (L.green_int_time T.ha D u (fire i x))) ie
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact c.fb_point (fun _ => L.column T.ha D u i x t) ht
      (fun _ j => c.norm h y hu i hx j ht)
  intro t ht x hx
  have m := Ioo_subset_Icc_self ht.1
  exact c.fb_point (fun i => L.column T.ha D t i (x i) t) m (fun i j => c.norm h y ht i (hx i) j m)
end
end NewtonI.Coordinates

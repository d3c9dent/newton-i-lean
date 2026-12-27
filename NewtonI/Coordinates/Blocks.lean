import NewtonI.Coordinates.Binary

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
variable {n : ℕ} {x y : State n} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open Exterior
variable {H : Full A.n} {M : SimpleGraph H.verts} {T : Twin P Q} {C B ε ν D : ℝ}

/-- Shrink the trip budget, reserving a fixed factor for passage between the
Euclidean norm of a binary block and the pointwise max norm. -/
lemma enlarge {k : Kernel (Fin A.n)} {J : Sym2 (Fin A.n) → Prop}
    (h : Propagation H (P.commonTime Q) B P.N ε ν k J) (hc : C ≤ B) (he : 0 ≤ ε) :
    Propagation H (P.commonTime Q) C P.N (2*ε) ν k J := by
  constructor
  · intro i j p hp hs I hI F hm
    obtain ⟨a,b⟩ := h.paths hp hs I (hI.trans hc) F hm
    exact ⟨a,fun R r => ⟨(b R r).1,(b R r).2.trans
      (Real.rpow_le_rpow_of_exponent_le P.one (by linarith))⟩⟩
  intro i j a m I U V u v
  obtain ⟨b,c⟩ := h.pair i j a m I U V u v
  exact ⟨b,fun R r => ⟨(c R r).1,(c R r).2.trans
    (Real.rpow_le_rpow_of_exponent_le P.one (by linarith))⟩⟩

def BinaryTransfer (P Q : Trial A) (H : Full A.n) (ν D : ℝ) :=
  ∀ i j : Fin A.n, H.Adj i j → P.markedJoint Q ν s(i,j) →
    P.SameCell Q (P.label s(i,j)) →
    ∀ {s t : ℝ}, s ∈ P.commonSet Q → t ∈ P.commonSet Q →
      ‖(Twin.duoSys P Q H (P.label s(i,j))).transfer t s‖ ≤ D

theorem physical_pair (T : Twin P Q) (mt : Matching M)
    (prop : Propagation H (P.commonTime Q) B P.N ε ν T.kE (P.markedPassage Q ν))
    (binary : BinaryTransfer P Q H ν (P.N^(6*ε+3*ν)))
    (hs : 2 ≤ P.N^ε) (he : 0 ≤ ε)
    {i j : H.verts} (m : M.Adj i j) (adj : H.Adj i j)
    (pair : P.markedJoint Q ν s(i.val,j.val))
    (cases : (P.nonTiny s(i.val,j.val) ∧ Q.nonTiny s(i.val,j.val)) ∨
      P.SameCell Q (P.label s(i.val,j.val)))
    (r : Trip (P.commonTime Q)) (x : State A.n) :
    ‖step T.ha (T.ref M) r.dst r.src x i‖ ≤ P.N^(6*(2*ε)+3*ν)*max ‖x i‖ ‖x j‖ := by
  have pm := Real.rpow_nonneg P.nn.le (6*ε+3*ν)
  have up : 2 * P.N^(6*ε+3*ν) ≤ P.N^(6*(2*ε)+3*ν) := by
    refine (mul_le_mul_of_nonneg_right hs pm).trans ?_
    rw [← Real.rpow_add P.nn]
    exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith)
  rcases cases with small | cell
  · obtain ⟨⟨R,tr,_⟩,b⟩ := prop.pair i j adj ⟨pair,small⟩ r T.field T.field (T.raw _) (T.raw _)
    have n := R.le_of_opNorm_le (b R tr).2 (Twin.double i j x)
    rw [← T.joint_step mt m tr,double_bound,double_bound] at n
    exact ((le_max_left ..).trans n).trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left pm (by norm_num : (1:ℝ) ≤ 2)).trans up) (by positivity))
  have bd := binary i j adj pair cell r.left r.right
  apply le_trans _ (mul_le_mul_of_nonneg_right up (by positivity : 0 ≤ max ‖x i‖ ‖x j‖))
  have ne := adj.ne
  rw [show P.label s(i.val,j.val) = Edge.make ne from Timing.edge_pair P.thre ne] at bd
  rcases Edge.orientation ne with ⟨a,b⟩ | ⟨a,b⟩
  · exact (le_max_left ..).trans (T.binary_step mt _ a.symm b.symm m r.left r.right bd x)
  have z := T.binary_step mt _ a.symm b.symm m.symm r.left r.right bd x
  rw [max_comm ‖x j‖] at z
  exact (le_max_right ..).trans z
end
end NewtonI.Coordinates

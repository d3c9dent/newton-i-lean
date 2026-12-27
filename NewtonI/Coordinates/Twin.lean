import NewtonI.Coordinates.Measure
import NewtonI.Outside.Binary
import CoulombR3.Section3.CoordinatesBase

/-! Physical reference system on two attractive prefixes. The first-order
kinematic row is unchanged. Every interaction is the signed Newton secant. -/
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

structure Twin (P Q : Trial A) : Prop where
  hn : 0 < (A.n:ℝ)

theorem twin (P Q : Trial A) : Twin P Q := ⟨P.P.nn⟩

namespace Twin
variable (T : Twin P Q)

include T in
lemma ha : 0 ≤ P.commonTime Q := P.common_zero Q
include T in
lemma left : P.P.x ∈ domain (P.commonTime Q) :=
  ⟨_,P.P.regular.mono (min_le_left _ _)⟩
include T in
lemma right : Q.P.x ∈ domain (P.commonTime Q) :=
  ⟨_,Q.P.regular.mono (min_le_right _ _)⟩

def net (_T : Twin P Q) : Orbit.Path (P.commonTime Q) (Orbit.Network A.n) := by
  refine ⟨fun t => network (P.P.z t) (Q.P.z t),?_⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (network_cont P.P.nn (P.P.regular.apart _ (P.common_left Q t.property))
    (Q.P.regular.apart _ (P.common_right Q t.property))).comp
    (f:=fun s : Seg (P.commonTime Q) => (P.P.z s,Q.P.z s))
    (((P.P.regular.cont.mono (P.common_left Q)).domRestrict.continuousAt).prodMk
      (Q.P.regular.cont.mono (P.common_right Q)).domRestrict.continuousAt)

def block (i j : Fin A.n) : Orbit.Path (P.commonTime Q) (Op R3) :=
  ⟨fun t => T.net t i j,by fun_prop⟩

lemma block_val {i j : Fin A.n} (h : i ≠ j) (t : Seg (P.commonTime Q)) :
    T.block i j t = P.signed Q (P.label s(i,j)) t := by
  rw [P.signed_pair Q h]
  simp only [block,net,ContinuousMap.coe_mk,network,Pi.neg_apply,bonds,ite_eq_right h]
  change Secant.matrix P.N (P.P.y i j t) (Q.P.y i j t) = _
  unfold Trial.signed
  rcases Edge.orientation h with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  rw [a,b, show P.P.y j i t = -P.P.y i j t from (neg_sub ..).symm,
    show Q.P.y j i t = -Q.P.y i j t from (neg_sub ..).symm, Secant.reverse]

lemma block_symm (i j : Fin A.n) : T.block i j = T.block j i := by
  by_cases h : i = j
  · rw [h]
  exact ContinuousMap.ext fun t => by rw [T.block_val h, T.block_val (Ne.symm h),Sym2.eq_swap]

lemma full : coeff (P.commonTime Q) T.hn T.left T.right =
    (⟨fun t => system (T.net t),system_cont.comp T.net.continuous⟩ :
      Orbit.Path (P.commonTime Q) (Op (State A.n))) := by
  ext t : 1
  rw [coeff_val, P.P.regular.evolve_eq P.P.size (P.common_left Q t.property),
    Q.P.regular.evolve_eq Q.P.size (P.common_right Q t.property)]
  rfl

def K (_T : Twin P Q) (l : Sym2 (Fin A.n)) := P.bare Q l

lemma dominates (i j : Fin A.n) (ne : i ≠ j) : Dominates (T.block i j) (T.K s(i,j)) := by
  refine ⟨P.kernel_cont Q _ _ (P.common_left Q) (P.common_right Q),fun t => ?_⟩
  rw [T.block_val ne]
  exact P.signed_bound Q _ t.property

def term (e : Sym2 V) : Force (P.commonTime Q) V :=
  pair (ends e).1 (ends e).2 (T.block (ends e).1 (ends e).2)

lemma term_mk (p q : V) : T.term s(p,q) = pair p q (T.block p q) := by
  unfold term
  rcases Sym2.eq_iff.mp (ends_eq s(p,q)) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,T.block_symm]
  funext i
  ext t x : 2
  change pair q p (T.block p q) i t x = pair p q (T.block p q) i t x
  rw [pair_val,pair_val]
  have h : CoulombR3.Section2.Particles.diff x q p = -CoulombR3.Section2.Particles.diff x p q := (neg_sub ..).symm
  rw [h,map_neg]
  split_ifs <;> abel

lemma term_acc (e : Sym2 V) : Accelerations (T.term e) := pair_acc _ _ _

end Twin
end
end NewtonI.Coordinates

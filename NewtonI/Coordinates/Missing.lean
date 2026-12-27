import NewtonI.Coordinates.Place
import NewtonI.Coordinates.Angular
import CoulombR3.Section3.CoordinatesHoles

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

open SimpleGraph Sync Reduction.Blocks PinMoment
variable {T : Twin P Q} {Y X δ σ ρ r : ℝ} {H : Full A.n}
  {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z S₀ : Finset (Sym2 H.verts)}

open Timing
variable {c B α ε : ℝ} {k : Trial.Ranks}

lemma boundary_weight (P : Trial A) (ha : 0 < α) (hz : 2*ε < k.ζ)
    {G : Trial.Chart A} (sub : G.1.sub = H) (b : P.Boundary k c B α ε G) :
    ∑ e ∈ holes H, P.eventW (embedEdge H e) ≤ 2*P.N^(2*ε-α) := by
  subst H
  have hi : 1 < P.N := by
    change 1 < (A.n:ℝ)
    exact_mod_cast (show 1 < A.n by have := P.thre; omega)
  exact CoulombR3.Section3.Coordinates.holes_sum hi hz ha (P.marked k.ν)
    G.1.sub P.eventW P.event_pos (fun e t l => (b.2 _ t).1 l)
    (fun j hj => (b.1 j hj).1.trans (b.1 j hj).2)

lemma star_cost (P : Trial A) (l : PairId A.n) :
    P.G.star (P.label l) ≤ Real.log P.N * P.eventW l := by
  have a : (P.G.path (P.label l)).Z ≤ Real.log P.N :=
    mul_le_of_le_one_left (Real.log_nonneg P.one) (P.G.path _).cost_one
  exact (P.star_le_Z_weight (e:=P.label l)).trans (mul_le_mul_of_nonneg_right a (P.event_pos _).le)

def edgeMass (T : Twin P Q) (H : Full A.n) (e : Sym2 H.verts) :=
  ∫ t in P.commonSet Q, T.K (embedEdge H e) t

lemma edgeMass_nn (T : Twin P Q) (H : Full A.n) (e : Sym2 H.verts) :
    0 ≤ edgeMass T H e := integral_nonneg (P.bare_nn Q _)

lemma edgeMass_bound (T : Twin P Q) (H : Full A.n) (e : Sym2 H.verts) :
    edgeMass T H e ≤ 4 * Real.log P.N * (P.eventW (embedEdge H e) + Q.eventW (embedEdge H e)) := by
  have a := (P.kernel_mass_star Q (P.label (embedEdge H e))).trans
    (mul_le_mul_of_nonneg_left (add_le_add (star_cost P (embedEdge H e))
      (star_cost Q (embedEdge H e))) (by norm_num : (0:ℝ) ≤ 4))
  rw [show Q.N = P.N from rfl,← mul_add,← mul_assoc] at a
  exact a

def sparseFee (N ε α : ℝ) := 64 * Real.log N * N ^ (2*ε-α)

lemma missing_mass (T : Twin P Q) (ha : 0 < α) (hz : 2*ε < k.ζ)
    {G G' : Trial.Chart A} (sub : G.1.sub = H) (sub' : G'.1.sub = H)
    (b : P.Boundary k c B α ε G) (b' : Q.Boundary k c B α ε G') :
    4 * (∑ e ∈ holes H, edgeMass T H e) ≤ sparseFee P.N ε α := by
  have a := Finset.sum_le_sum (s:=holes H) fun e _ => edgeMass_bound T H e
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at a
  have w := add_le_add (boundary_weight P ha hz sub b) (boundary_weight Q ha hz sub' b')
  rw [show Q.N = P.N from rfl] at w
  have m := a.trans (mul_le_mul_of_nonneg_left w (mul_nonneg (by norm_num) (Real.log_nonneg P.one)))
  unfold sparseFee
  linarith only [m]

lemma weak_pile (y : L.Bound T.ha D Y) (u : ∀ e ∈ J, ¬ e.IsDiag) :
    L.Cost T.ha D (T.pile J) 0 (4 * ∑ e ∈ J, edgeMass T H e) Y := by
  have s : ∀ e ∈ J, L.Cost T.ha D (T.term e) 0 (4*edgeMass T H e) Y := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      have ne : i.val ≠ j.val := fun a => u _ he (Sym2.mk_isDiag_iff.mpr (Subtype.ext a))
      rw [T.term_mk]
      exact y.weak i j (T.dominates _ _ ne) le_rfl
  simpa only [Finset.sum_const_zero,← Finset.mul_sum,Twin.pile] using
    Layout.Cost.sum J T.term (fun _ => 0) (fun e => 4 * edgeMass T H e) s

lemma holes_bill (y : L.Bound T.ha D Y) {η : ℝ}
    (m : 4 * (∑ e ∈ holes H, edgeMass T H e) ≤ η) : L.Cost T.ha D (T.pile (holes H)) 0 η Y :=
  (weak_pile y (J:=holes H) (fun _ h => (⊤ : SimpleGraph H.verts).not_isDiag_of_mem_edgeSet
    (edges_iff.mp (Finset.mem_sdiff.mp h).1))).mono le_rfl m y.1
end
end NewtonI.Coordinates

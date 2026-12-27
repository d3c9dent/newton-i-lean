import NewtonI.Coordinates.Incident
import NewtonI.Coordinates.Guard
import NewtonI.Coordinates.Feedback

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
def Ordered (T : Twin P Q) (V : Set (Fin A.n)) (L : Layout V)
    (E : Finset (Sym2 V)) (Y X : ℝ) :=
  L.Bound T.ha (T.base E) Y ∧ Real.exp (-X) ≤ |(L.matrix T.ha (T.base E)).det|

lemma Ordered.reg (h : Ordered T H.verts L J Y X) :
    (L.matrix T.ha (T.base J)).det ≠ 0 := abs_pos.mp ((Real.exp_pos _).trans_le h.2)

lemma Ordered.mono {u v : ℝ} (h : Ordered T H.verts L J Y X) (b : Y ≤ u) (q : X ≤ v) :
    Ordered T H.verts L J u v :=
  ⟨h.1.mono b, (Real.exp_le_exp.mpr (neg_le_neg q)).trans h.2⟩

lemma place {P₀ η Y' : ℝ} (old : Ordered T H.verts L J Y X) (fit : L.Fits (P.commonTime Q))
    (dis : Disjoint E J) (cost : Room Y Y' P₀ η δ)
    (bill : ∀ r ∈ Icc (0:ℝ) 1, (L.matrix T.ha (CoulombR3.Section3.Coordinates.stage (T.base J) (boost (T.pile E)) r)).det ≠ 0 →
      ∀ Z : ℝ, L.Bound T.ha (CoulombR3.Section3.Coordinates.stage (T.base J) (boost (T.pile E)) r) Z →
        L.Cost T.ha (CoulombR3.Section3.Coordinates.stage (T.base J) (boost (T.pile E)) r) (T.pile E) P₀ η Z) :
    Ordered T H.verts L (E ∪ J) Y' (δ + X) := by
  obtain ⟨_,b,h⟩ := cost.use fit old.1 old.reg (T.pile_acc E) bill
  unfold Ordered
  rw [Finset.union_comm,T.extend J E dis.symm,neg_add,Real.exp_add]
  exact ⟨b,(mul_le_mul_of_nonneg_left old.2 (Real.exp_pos _).le).trans h⟩

lemma one {P₀ η Y' : ℝ} (old : Ordered T H.verts L J Y X) (fit : L.Fits (P.commonTime Q))
    (dis : Disjoint {e} J) (cost : Room Y Y' P₀ η δ)
    (bill : ∀ r ∈ Icc (0:ℝ) 1, (L.matrix T.ha (CoulombR3.Section3.Coordinates.stage (T.base J) (boost (T.term e)) r)).det ≠ 0 →
      ∀ Z : ℝ, L.Bound T.ha (CoulombR3.Section3.Coordinates.stage (T.base J) (boost (T.term e)) r) Z →
        L.Cost T.ha (CoulombR3.Section3.Coordinates.stage (T.base J) (boost (T.term e)) r) (T.term e) P₀ η Z) :
    Ordered T H.verts L ({e} ∪ J) Y' (δ + X) := by
  apply place old fit dis cost
  rwa [Twin.pile,Finset.sum_singleton]

def holes (H : Full A.n) := edges (⊤ : SimpleGraph H.verts) \ edges H.coe

lemma holes_iff {i j : H.verts} :
    s(i,j) ∈ holes H ↔ i.val ≠ j.val ∧ s(i.val,j.val) ∉ H.edgeSet := by
  rw [holes,Finset.mem_sdiff,edges_iff,edges_iff]
  exact and_congr (by simp [Subtype.ext_iff]) Iff.rfl

lemma holes_out (h : J ⊆ edges H.coe) : Disjoint J (holes H) := by
  exact Finset.disjoint_left.mpr (fun _ j q => (Finset.mem_sdiff.mp q).2 (h j))

lemma last_eq (T : Twin P Q) (h : Disjoint S₀ J) (eq : S₀ ∪ J = edges H.coe) :
    lastStage T S₀ (J ∪ holes H) 1 = T.whole := by
  have u : S₀ ∪ (J ∪ holes H) = edges (⊤ : SimpleGraph H.verts) := by
    rw [← Finset.union_assoc,eq,holes]
    have l : edges H.coe ⊆ edges (⊤ : SimpleGraph H.verts) := by
      intro e he
      exact edges_iff.mpr (SimpleGraph.edgeSet_mono (le_top (a:=H.coe)) (edges_iff.mp he))
    exact Finset.union_sdiff_of_subset l
  have v : Disjoint S₀ (J ∪ holes H) :=
    Finset.disjoint_union_right.mpr ⟨h,holes_out (by rw [← eq]; exact Finset.subset_union_left)⟩
  rw [T.full_eq H.verts,← u,T.extend _ _ v,lastStage,lastForce,CoulombR3.Section3.Coordinates.stage,one_smul,add_boost,add_assoc]


end
end NewtonI.Coordinates

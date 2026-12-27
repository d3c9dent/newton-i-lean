import NewtonI.Plain.Stamp
import CoulombR3.Section3.CountLocalTilt

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}

open Counting (Tags core feasible)
variable {V : Type} [Fintype V] {D : SimpleGraph V} {m : ℕ} {W : Finset V}
  {x y : Tags D m} {U : ℝ}

def fog (D : SimpleGraph V) (W : Finset V) :=
  W ∪ W.biUnion (subNhd (core D))

lemma fog_card (w : stampVariation (Counting.tagged D x) ≤ U) (W : Finset V) :
    ((fog D W).card : ℝ) ≤ 3 * W.card + U := by
  have h (i : V) : ((subNhd (core D) i).card:ℝ) ≤
      2 + vertexVariation (Counting.tagged D x) i := by
    by_cases e : 3 ≤ (subNhd (core D) i).card
    · rw [show vertexVariation (Counting.tagged D x) i =
        ((subNhd (core D) i).card:ℝ)-2 from ite_eq_left e]
      linarith
    have p : ((subNhd (core D) i).card:ℝ) ≤ 2 :=
      by exact_mod_cast (show (subNhd (core D) i).card ≤ 2 by omega)
    exact p.trans (le_add_of_nonneg_right (vertexVariation_nonneg ..))
  have u := Finset.sum_le_sum (s:=W) (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Nat.cast_sum] at u
  have f := (Finset.sum_le_sum_of_subset_of_nonneg (f:=vertexVariation (Counting.tagged D x))
    (Finset.subset_univ W) (fun i _ _ => vertexVariation_nonneg _ _)).trans w
  have g : (fog D W).card ≤ W.card + ∑ i ∈ W, (subNhd (core D) i).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_biUnion_le) _)
  push_cast at *
  exact (Nat.cast_le.mpr g).trans (by push_cast;linarith)

def erases (W : Finset V) (e : Sym2 V) := ∃ i ∈ W, i ∈ e

lemma local_agree (c : ∀ e, ¬erases W e.val → x e = y e) (i : V) :
    vertexVariation (Counting.tagged D y) i ≤ vertexVariation (Counting.tagged D x) i +
      (if i ∈ fog D W then 1 else 0) := by
  by_cases h : (subNhd (core D) i).card = 2
  · obtain ⟨a,b,n,e⟩ := Finset.card_eq_two.mp h
    rw [vertexVariation_eq_pair (Counting.tagged D y) (v:=i) n e,
      vertexVariation_eq_pair (Counting.tagged D x) (v:=i) n e]
    split_ifs with hv
    · apply le_trans _ (le_add_of_nonneg_left (abs_nonneg _))
      rw [abs_le]
      constructor <;> linarith only [normStamp_nonneg (Counting.tagged D y) s(i,a),
        normStamp_nonneg (Counting.tagged D y) s(i,b),normStamp_le_one (Counting.tagged D y) s(i,a),
        normStamp_le_one (Counting.tagged D y) s(i,b)]
    have r (v) (hv' : v ∈ subNhd (core D) i) :
        normStamp (Counting.tagged D x) s(i,v) = normStamp (Counting.tagged D y) s(i,v) := by
      have u : (core D).Adj i v := (Finset.mem_filter.mp hv').2
      have g : s(i,v) ∈ D.edgeSet := (doublePrune_le (Counting.graph D)).2 u
      have z : ¬erases W s(i,v) := by
        rintro ⟨j,hj,l⟩
        rcases Sym2.mem_iff.mp l with rfl|rfl
        · exact hv (Finset.mem_union_left _ hj)
        · exact hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hj,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.symm⟩⟩))
      simp only [normStamp,Counting.tagged,dif_pos g,c ⟨_,g⟩ z]
    rw [r a (by simp [e]),r b (by simp [e]),add_zero]
  have e : vertexVariation (Counting.tagged D y) i = vertexVariation (Counting.tagged D x) i := by
    unfold Counting.core at h
    unfold vertexVariation
    simp [show (Counting.tagged D y).sub = Counting.graph D from rfl,
      show (Counting.tagged D x).sub = Counting.graph D from rfl,h]
  rw [e]
  exact le_add_of_nonneg_right (by split <;> simp)

lemma mask_forget (w : x ∈ feasible D m U) (c : ∀ e, ¬erases W e.val → x e = y e) :
    y ∈ feasible D m (2*U+3*W.card) := by
  have v := (Finset.mem_filter.mp w).2
  apply mem_feasible
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => local_agree c i)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    show Finset.univ.filter (· ∈ fog D W) = fog D W by ext; simp] at a
  exact a.trans ((add_le_add v (fog_card v W)).trans (by linarith))

end
end NewtonI.Plain


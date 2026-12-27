import NewtonI.Net.Restoration
import CoulombR3.Section1.BulkProof

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ}

open Mask
variable {β : ℝ}

def strong (β : ℝ) : SimpleGraph (Fin A.n) where
  Adj i j := i ≠ j ∧ R.N^β < weight R.G.w i j
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [symmetric _ j i]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

abbrev trees (β : ℝ) := IsWeightTreeBound (weight R.G.w) (symmetric R.G.w)
  (bulkK0 β) (R.N^(2:ℝ))
abbrev block (β : ℝ) := bulkStrongComponent (R.strong β)
abbrev union (β : ℝ) (i j : Fin A.n) := R.block β i ∪ R.block β j

theorem block_size (ht : R.trees β) (hβ : 0 < β) (i : Fin A.n) :
    (R.block β i).card ≤ bulkK0 β :=
  strongComponent_card_le_of_treeBound _ _ _ _ _ _ (fun _ _ => Iff.rfl) ht
    R.G.N_one hβ (beta_mul_bulkK0_ge_four hβ) i
theorem union_size (ht : R.trees β) (hβ : 0 < β) (i j : Fin A.n) :
    (R.union β i j).card ≤ 2*bulkK0 β := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (R.block_size ht hβ _) (R.block_size ht hβ _))

def closed (β : ℝ) (S : Finset (Fin A.n)) : Prop :=
  ∀ i ∈ S, ∀ j, (R.strong β).Adj i j → j ∈ S

lemma closed_block (β : ℝ) (i : Fin A.n) : R.closed β (R.block β i) := by
  intro j h k hj
  exact (mem_bulkStrongComponent _ _ _).mpr (((mem_bulkStrongComponent _ _ _).mp h).trans hj.reachable)
lemma closed_union (β : ℝ) (i j : Fin A.n) : R.closed β (R.union β i j) := by
  intro k hk z hz
  exact Finset.mem_union.mpr ((Finset.mem_union.mp hk).imp
    (fun h => R.closed_block β i _ h z hz) (fun h => R.closed_block β j _ h z hz))

abbrev enum (S : Finset (Fin A.n)) := (S.orderEmbOfFin rfl).toEmbedding
lemma ordered_mem {S : Finset (Fin A.n)} (i : Fin S.card) : enum S i ∈ S :=
  S.orderEmbOfFin_mem _ _
lemma ordered_surj {S : Finset (Fin A.n)} (h : i ∈ S) : ∃ z, enum S z = i := by
  have he : i ∈ Finset.univ.image (S.orderEmbOfFin rfl) := by rwa [Finset.image_orderEmbOfFin_univ]
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp he
  exact ⟨z,hz⟩

def full (S : Finset (Fin A.n)) : Net.Selection A S.card := ⟨R,enum S,fun _ _ => true⟩
def partialBlock (β : ℝ) (i : Fin A.n) : Net.Selection A (R.block β i).card :=
  ⟨R,enum (R.block β i), fun a b => decide
    ((R.strong β).Adj (enum (R.block β i) a) (enum (R.block β i) b))⟩

lemma full_sealed {S : Finset (Fin A.n)} (h : R.closed β S) :
    (R.full S).sealedAt (R.N^β) := by
  intro a j h' hj
  obtain ⟨b,hb⟩ := ordered_surj (h _ (ordered_mem a) j ⟨h',hj⟩)
  have hne : a ≠ b := by intro he; subst b; exact h' hb
  exact Finset.mem_map.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hne⟩,hb⟩

lemma partial_sealed (β : ℝ) (i : Fin A.n) :
    (R.partialBlock β i).sealedAt (R.N^β) := by
  intro a j h' hj
  have ha : (R.strong β).Adj (enum (R.block β i) a) j := ⟨h',hj⟩
  obtain ⟨b,hb⟩ := ordered_surj (R.closed_block β i _ (ordered_mem a) j ha)
  have hne : a ≠ b := by intro he; subst b; exact h' hb
  refine Finset.mem_map.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hne⟩,hb⟩
  change decide ((R.strong β).Adj _ _) = true
  rw [decide_eq_true_eq,hb]
  exact ha

end
end NewtonI.Physical.Trial

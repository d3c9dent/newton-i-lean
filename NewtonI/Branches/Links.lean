import NewtonI.Reduce.Ranks

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Branches
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 Physical Physical.Trial Timing
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {n : ℕ} {i j k x y : Fin n} {σ τ : Finset (Arm n)} {a b : Arm n}

def links (i : Fin n) : Arm n → Finset (PairId n)
  | .inl j => {s(i,j)}
  | .inr (j,k) => {s(i,j),s(j,k)}
def allLinks (i : Fin n) (σ : Finset (Arm n)) := σ.biUnion (links i)
def sites (i : Fin n) (σ : Finset (Arm n)) := insert i (σ.biUnion Arm.vertices)

lemma single : Arm.ValidFrom i (.inl j) ↔ i ≠ j := by simp [Arm.ValidFrom,Arm.vertices,Arm.Distinct]
lemma double : Arm.ValidFrom i (.inr (j,k)) ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  simp [Arm.ValidFrom,Arm.vertices,Arm.Distinct,and_assoc]
lemma diff (h : i ≠ k) : s(i,j) ≠ s(j,k) :=
  fun he => h (by rcases Sym2.eq_iff.mp he with t|t <;> grind)

lemma endpoints (h : Arm.ValidFrom i a) (e : s(x,y) ∈ links i a) :
    x ≠ y ∧ (x = i ∨ x ∈ a.vertices) ∧ (y = i ∨ y ∈ a.vertices) := by
  rcases a with j|⟨j,k⟩
  · rw [single] at h
    simp only [links,Finset.mem_singleton,Sym2.eq_iff] at e
    simp only [Arm.vertices,Finset.mem_singleton]
    grind
  rw [double] at h
  simp only [links,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff] at e
  simp only [Arm.vertices,Finset.mem_insert,Finset.mem_singleton]
  grind

lemma separated (h : IsArmFamily i σ) : (↑σ : Set (Arm n)).PairwiseDisjoint (links i) := by
  intro a ha b hb ne
  refine Finset.disjoint_left.mpr ?_
  intro e ea eb
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hne,hx,hy⟩ := endpoints (h.1 a ha) ea
    obtain ⟨_,hx',hy'⟩ := endpoints (h.1 b hb) eb
    have hh := Finset.disjoint_left.mp (h.2 a ha b hb ne)
    by_cases hxi : x = i
    · have hyi : y ≠ i := hxi ▸ hne.symm
      exact hh (hy.resolve_left hyi) (hy'.resolve_left hyi)
    exact hh (hx.resolve_left hxi) (hx'.resolve_left hxi)

lemma no_root (h : IsArmFamily i σ) : i ∉ σ.biUnion Arm.vertices := by
  intro hi
  obtain ⟨a,ha,hv⟩ := Finset.mem_biUnion.mp hi
  exact (h.1 a ha).1 hv

lemma count (h : IsArmFamily i σ) : (allLinks i σ).card = (σ.biUnion Arm.vertices).card := by
  have hv : (↑σ : Set (Arm n)).PairwiseDisjoint Arm.vertices :=
    fun _ ha _ hb ne => h.2 _ ha _ hb ne
  rw [allLinks,Finset.card_biUnion (separated h),Finset.card_biUnion hv]
  refine Finset.sum_congr rfl ?_
  rintro (j|⟨j,k⟩) ha
  · rfl
  obtain ⟨_,hk,hjk⟩ := double.mp (h.1 _ ha)
  rw [links,Arm.vertices,Finset.card_pair (diff hk),Finset.card_pair hjk]

lemma length_bound (h : IsArmFamily i σ) : (allLinks i σ).card ≤ 2*σ.card := by
  rw [allLinks,Finset.card_biUnion (separated h),mul_comm]
  calc
    _ ≤ ∑ _a ∈ σ, 2 := by
      refine Finset.sum_le_sum ?_
      rintro (j|⟨j,k⟩) ha
      · simp [links]
      rw [links,Finset.card_pair (diff (double.mp (h.1 _ ha)).2.1)]
    _ = _ := by simp

end
end NewtonI.Branches

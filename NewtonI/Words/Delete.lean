import NewtonI.Words.Centers

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

namespace Centers
variable (C : Centers E) {p q : Mark E} {A B L : List (Mark E)} {S : Finset (E × Bool)}
def hasKept (L : List (Mark E)) :=
  ∀ p ∈ L, p.2.2 = false → ∃ q ∈ L, q.2.1 = p.2.1 ∧ q.2.2 = true ∧
    |q.1-C.τ p.2.1| ≤ |p.1-C.τ p.2.1|
def covers (S : Finset (E × Bool)) (L : List (Mark E)) :=
  ∀ p ∈ L, p.2.2 = false → C.zone p ∈ S
abbrev gaps (L : List (Mark E)) := orderedGapProd (L.map Prod.fst)

lemma sub_del (A B : List (Mark E)) (p : Mark E) : (A ++ B).Sublist (A ++ p :: B) :=
  List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)

lemma keep_del (hp : p.2.2 = false) (hq : q.2.2 = true) (h : q ∈ A ++ p :: B) :
    q ∈ A ++ B := by
  have hn : q ≠ p := by rintro rfl; simp_all
  simp only [List.mem_append,List.mem_cons] at h ⊢
  tauto

lemma sorted_del {τ : ℝ} (hs : ((A ++ p :: B).map Prod.fst).Pairwise (· ≤ ·))
    (hq : q ∈ A ++ B) (he : |q.1-τ| ≤ |p.1-τ|) :
    gaps (A ++ p :: B) ≤ 2*|p.1-τ| * gaps (A ++ B) := by
  have hq' : q.1 ∈ A.map Prod.fst ++ B.map Prod.fst := by
    rw [← List.map_append]; exact List.mem_map_of_mem hq
  simp only [gaps,List.map_append,List.map_cons] at hs ⊢
  exact orderedGapProd_delete_one_le hs hq' he

lemma erase_step (hp : p.2.2 = false)
    (hs : ((A ++ p :: B).map Prod.fst).Pairwise (· ≤ ·))
    (hk : C.hasKept (A ++ p :: B)) (hc : C.covers S (A ++ p :: B))
    (hm : ∀ q ∈ A ++ B, q.2.2 = false → C.near q.2.1 q.1 ≤ C.near p.2.1 p.1) :
    ∃ S', C.covers S' (A ++ B) ∧ ∃ r : ℝ, 0 ≤ r ∧
      gaps (A ++ p :: B) ≤ r*gaps (A ++ B) ∧ r*C.fee S' ≤ 2*C.d p.2.1 p.1*C.fee S := by
  have hn : C.covers S (A ++ B) := fun _ h => hc _ ((sub_del A B p).subset h)
  by_cases h : ∃ q ∈ A ++ B, q.2.2 = false ∧ C.zone q = C.zone p
  · obtain ⟨q,hq,hf,hz⟩ := h
    have hd := hm q hq hf
    rw [C.near_eq q,C.near_eq p,hz] at hd
    refine ⟨S,hn,_,mul_nonneg (by norm_num : (0:ℝ)≤2) (abs_nonneg _),sorted_del hs hq hd,?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((C.near_eq p).ge.trans (C.d_near _ _)) (by norm_num)) (C.fee_pos S).le
  have he : C.covers (S.erase (C.zone p)) (A ++ B) :=
    fun q hq hf => Finset.mem_erase.mpr ⟨fun hz => h ⟨q,hq,hf,hz⟩,hn _ hq hf⟩
  obtain ⟨q,hq,_,ht,hd⟩ := hk p (by simp) hp
  refine ⟨_,he,_,mul_nonneg (by norm_num : (0:ℝ)≤2) (abs_nonneg _),
    sorted_del hs (keep_del hp ht hq) hd,?_⟩
  rw [C.fee_erase (hc p (by simp) hp)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (C.full _ _)
    (by norm_num : (0:ℝ) ≤ 2)) (C.fee_pos _).le).trans_eq (by ring)
end Centers

end
end NewtonI.Words

import NewtonI.Words.Delete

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
variable (C : Centers E)

abbrev extras (L : List (Mark E)) := L.filter fun p => !p.2.2
abbrev kept (L : List (Mark E)) := L.filter fun p => p.2.2
def weight (L : List (Mark E)) := ((extras L).map fun p => 2*C.d p.2.1 p.1).prod

lemma weight_nn (L : List (Mark E)) : 0 ≤ C.weight L := by
  apply List.prod_nonneg
  intro r hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  exact mul_nonneg (by norm_num) (C.dn _ _)

lemma weight_step {p : Mark E} (A B : List (Mark E)) (hp : p.2.2 = false) :
    C.weight (A ++ p :: B) = 2*C.d p.2.1 p.1 * C.weight (A ++ B) := by
  simp [weight,extras,hp]; ring

lemma lagword (L : List (Mark E)) (S : Finset (E × Bool))
    (hs : (L.map Prod.fst).Pairwise (· ≤ ·)) (hk : C.hasKept L) (hc : C.covers S L) :
    gaps L ≤ C.fee S * gaps (kept L) * C.weight L := by
  induction hn : (extras L).length generalizing L S with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero hn
    have hj : kept L = L := by
      apply List.filter_eq_self.mpr
      intro p hp
      by_contra h
      have h' : p ∈ extras L := List.mem_filter.mpr ⟨hp,by simpa using h⟩
      simp [he] at h'
    rw [hj,weight,he,List.map_nil,List.prod_nil,mul_one]
    exact le_mul_of_one_le_left (orderedGapProd_nonneg _) (Finset.one_le_prod₀ (fun _ _ => C.one _))
  | succ k ih =>
    have hne : (extras L).toFinset.Nonempty := by
      obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil (extras L) (by intro h; simp [h] at hn)
      exact ⟨p,List.mem_toFinset.mpr hp⟩
    obtain ⟨p,hp,hm⟩ := Finset.exists_max_image (extras L).toFinset
      (fun r => C.near r.2.1 r.1) hne
    have hp' := List.mem_filter.mp (List.mem_toFinset.mp hp)
    have hf : p.2.2 = false := by simpa using hp'.2
    obtain ⟨A,B,rfl⟩ := List.append_of_mem hp'.1
    have sub := sub_del A B p
    obtain ⟨S',hc',r,hr,hg,hd⟩ := C.erase_step hf hs hk hc
      (fun q hq h => hm q (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨sub.subset hq,by simp [h]⟩)))
    have hh : (extras (A ++ B)).length = k := by
      simp only [extras,List.filter_append,List.filter_cons,hf,Bool.not_false,↓reduceIte,
        List.length_append,List.length_cons] at hn ⊢
      omega
    have hk' : C.hasKept (A ++ B) := by
      intro q hq h
      obtain ⟨u,hu,he,hu',ht⟩ := hk q (sub.subset hq) h
      exact ⟨u,keep_del hf hu' hu,he,hu',ht⟩
    have hx := ih (A ++ B) S' (hs.sublist (sub.map _)) hk' hc' hh
    have he : kept (A ++ p :: B) = kept (A ++ B) := by simp [kept,hf]
    rw [he,C.weight_step A B hf]
    apply (hg.trans (mul_le_mul_of_nonneg_left hx hr)).trans
    rw [← mul_assoc,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
      (orderedGapProd_nonneg _)) (C.weight_nn _)).trans_eq (by ring)
end Centers

end
end NewtonI.Words

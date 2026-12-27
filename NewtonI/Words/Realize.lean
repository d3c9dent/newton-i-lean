import NewtonI.Words.Support

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

variable [Fintype V] {l n m R M : ℕ} {D H : G.Subgraph} {Reg B : Set (Sym2 V)}
lemma expand_mono {I J : Type*} [LinearOrder I] [Fintype I] [LinearOrder J]
    (hm : 0 < m) {ι : I → J} (hi : StrictMono ι)
    {a : I → Fin m} (ha : Monotone a) :
    ∃ b : J → Fin m, Monotone b ∧ ∀ i, b (ι i) = a i := by
  have : NeZero m := ⟨hm.ne'⟩
  let s (j : J) := Finset.univ.filter fun i => ι i ≤ j
  refine ⟨fun j => (s j).sup a,?_,?_⟩
  · intro i j hij
    refine Finset.sup_mono (fun k hk => ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (Finset.mem_filter.mp hk).2 hij⟩
  intro i
  apply le_antisymm
  · exact Finset.sup_le (fun k hk => ha (hi.le_iff_le.mp (Finset.mem_filter.mp hk).2))
  exact Finset.le_sup (f:=a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩)

structure Lifted (D H : G.Subgraph) (Reg B : Set (Sym2 V)) (R M : ℕ)
    (E : Fin l → Sym2 V) (W : ForceWalk G n) (ι : Fin l → Fin n) : Prop where
  target : W.support = H
  bounds : Route.Bounded W Reg B R M
  steps : ∀ j, W.edges (ι j) = E j
  order : StrictMono ι ∨ StrictAnti ι
  real : ∀ j, W.edges j ∉ B → ∃ i, ι i = j

def Allowed (D H : G.Subgraph) (Reg B : Set (Sym2 V)) (R M : ℕ) {l : ℕ} (E : Fin l → Sym2 V) :=
  ∃ (n : ℕ) (W : ForceWalk G n) (ι : Fin l → Fin n), Lifted D H Reg B R M E W ι

lemma realize (hm : 0 < m) {E : Fin l → Sym2 V} (ha : Allowed D H Reg B R M E)
    (J : support D → Fin l) (hj : ∀ e, E (J e) = e.val)
    (a : Fin l → Fin m) (hu : Monotone a) : Realized D H Reg B R M (a ∘ J) := by
  obtain ⟨n,W,ι,h⟩ := ha
  have hex : ∃ σ : Fin n → Fin m, (Monotone σ ∨ Antitone σ) ∧ ∀ i, σ (ι i) = a i := by
    rcases h.order with h'|h'
    · obtain ⟨σ,hs,hg⟩ := expand_mono hm h' hu
      exact ⟨σ,Or.inl hs,hg⟩
    obtain ⟨σ,hs,hg⟩ := expand_mono hm h'.dual_right hu
    exact ⟨σ,Or.inr hs.dual_left,hg⟩
  obtain ⟨σ,hs,hg⟩ := hex
  have he (e : Sym2 V) : ∃ j : Fin n, (e ∈ H.edgeSet → W.edges j = e) ∧
      (∀ he : e ∈ support D, σ j = a (J ⟨e,he⟩)) := by
    by_cases hd : e ∈ support D
    · exact ⟨ι (J ⟨e,hd⟩),fun _ => (h.steps _).trans (hj _),fun _ => hg _⟩
    by_cases hh : e ∈ H.edgeSet
    · rw [← h.target,W.support_edgeSet] at hh
      obtain ⟨j,hj⟩ := hh
      exact ⟨j,fun _ => hj,fun he => (hd he).elim⟩
    exact ⟨⟨0,h.bounds.length⟩,fun h' => (hh h').elim,fun he => (hd he).elim⟩
  choose K hk hr using he
  exact ⟨n,W,K,σ,h.target,h.bounds,hs,hk,fun e => hr _ e.2⟩

end
end NewtonI.Words

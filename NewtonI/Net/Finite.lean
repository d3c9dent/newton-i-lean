import NewtonI.Net.Link

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

/-- All centres must come from the indicated set. -/
def Covered {α : Type*} (P : α → Prop) (B : ℝ) (rel : α → α → Prop) :=
  ∃ S : Finset α, (S.card:ℝ) ≤ B ∧ (∀ y ∈ S, P y) ∧ ∀ x, P x → ∃ y ∈ S, rel x y

namespace Covered
variable {α β ι : Type*} {P Q : α → Prop} {B C : ℝ} {r r' : α → α → Prop}

lemma mono (h : Covered P B r) (hb : B ≤ C) (hr : ∀ x y, P x → P y → r x y → r' x y) :
    Covered P C r' := by
  obtain ⟨S,hS,hP,h⟩ := h
  refine ⟨S,hS.trans hb,hP,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h x hx
  exact ⟨y,hy,hr x y hx (hP y hy) hxy⟩

lemma enlarge (h : Covered P B r) (hb : B ≤ C) : Covered P C r :=
  h.mono hb (fun _ _ _ _ h => h)

lemma indexed (J : Finset ι) (S : ι → α → Prop) (w : ι → ℝ)
    (hh : ∀ x, P x ↔ ∃ i ∈ J, S i x)
    (hs : ∀ i ∈ J, Covered (S i) (w i) r) (hw : ∑ i ∈ J, w i ≤ B) :
    Covered P B r := by
  choose! A card mem hit using hs
  refine ⟨J.biUnion A,?_,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum]
    exact (Finset.sum_le_sum card).trans hw
  · intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    exact (hh x).mpr ⟨i,hi,mem _ hi _ hx⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := (hh x).mp hx
    obtain ⟨y,hy,hxy⟩ := hit i hi x hx
    exact ⟨y,Finset.mem_biUnion.mpr ⟨i,hi,hy⟩,hxy⟩

lemma union (hp : Covered P B r) (hq : Covered Q C r) :
    Covered (fun x => P x ∨ Q x) (B+C) r := by
  obtain ⟨S,hs,hp,hs'⟩ := hp
  obtain ⟨T,ht,hq,ht'⟩ := hq
  refine ⟨S ∪ T,?_,fun x hx => (Finset.mem_union.mp hx).imp (hp x) (hq x),?_⟩
  · exact (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
      (by rw [Nat.cast_add]; exact add_le_add hs ht)
  · rintro x (hx|hx)
    · obtain ⟨y,hy,h⟩ := hs' x hx
      exact ⟨y,Finset.mem_union_left _ hy,h⟩
    obtain ⟨y,hy,h⟩ := ht' x hx
    exact ⟨y,Finset.mem_union_right _ hy,h⟩

/-- Keep just one realization per nonempty code. Works for the empty class. -/
lemma realize (S : Finset β) (hc : (S.card:ℝ) ≤ B) (f : α → β → Prop)
    (full : ∀ x, P x → ∃ z ∈ S, f x z)
    (close : ∀ x y z, P x → P y → f x z → f y z → r x y) : Covered P B r := by
  let T := S.filter (fun z => ∃ y, P y ∧ f y z)
  have hT : ∀ z : ↥T, ∃ y, P y ∧ f y z.val :=
    fun z => (Finset.mem_filter.mp z.property).2
  choose g hg hf using hT
  refine ⟨T.attach.image g,?_,?_,?_⟩
  · apply le_trans _ hc
    exact Nat.cast_le.mpr (Finset.card_image_le.trans (by
      rw [Finset.card_attach]; exact Finset.card_filter_le _ _))
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact hg z
  · intro x hx
    obtain ⟨z,hz,h⟩ := full x hx
    let w : ↥T := ⟨z,Finset.mem_filter.mpr ⟨hz,x,hx,h⟩⟩
    exact ⟨g w,Finset.mem_image.mpr ⟨w,Finset.mem_attach _ _,rfl⟩,
      close x _ _ hx (hg w) h (hf w)⟩

lemma map {W : β → Prop} {s : β → β → Prop} (h : Covered P B r)
    (f : ∀ x, P x → β) (full : ∀ y, W y ↔ ∃ x, ∃ hx : P x, f x hx = y)
    (close : ∀ x y hx hy, r x y → s (f x hx) (f y hy)) : Covered W B s := by
  obtain ⟨S,hS,hm,hh⟩ := h
  let g := fun x : ↥S => f x (hm _ x.property)
  refine ⟨S.attach.image g,?_,?_,?_⟩
  · apply le_trans _ hS
    exact Nat.cast_le.mpr (Finset.card_image_le.trans (by rw [Finset.card_attach]))
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact (full _).mpr ⟨x,hm _ x.property,rfl⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (full y).mp hy
    obtain ⟨z,hz,h⟩ := hh x hx
    exact ⟨g ⟨z,hz⟩,Finset.mem_image.mpr ⟨⟨z,hz⟩,Finset.mem_attach _ _,rfl⟩,close _ _ _ _ h⟩

end Covered

end
end NewtonI.Net

import NewtonI.Words.Shape
import NewtonI.Words.Extension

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

structure Frame (D H : G.Subgraph) (B : Set (Sym2 V)) : Prop where
  sub : support D ⊆ support H
  outside : ∀ e ∈ support H, e ∉ support D ↔ e ∈ B

/-- Stamps of the real letters are realized by a chronological lift.
Only the full, lifted support is required to be connected. -/
def Realized (D H : G.Subgraph) (Reg B : Set (Sym2 V)) (R M : ℕ)
    (ℓ : support D → Fin m) :=
  ∃ (n : ℕ) (W : ForceWalk G n) (K : Sym2 V → Fin n) (σ : Fin n → Fin m),
    W.support = H ∧ Route.Bounded W Reg B R M ∧
    (Monotone σ ∨ Antitone σ) ∧ (∀ e ∈ H.edgeSet, W.edges (K e) = e) ∧
      ∀ e : support D, σ (K e.val) = ℓ e

def stepBack (x y : Fin m) := x=y ∨ 0 < y.val ∧ x.val+1=y.val
lemma stepBack.dist {x y : Fin m} (h : stepBack x y) : |((x:ℕ):ℝ)-(y:ℕ)| ≤ 1 := by
  rcases h with rfl|⟨_,h⟩
  · simp
  rw [← h,Nat.cast_add,Nat.cast_one]
  ring_nf
  norm_num

variable (F : Frame D H B)
lemma legal_of_realized (hm : 0 < m) (hn : (support H).card ≤ 200*m)
    {ℓ₀ : support D → Fin m} (h : Realized D H Reg B R M ℓ₀)
    (U : Finset (Sym2 V)) (C : ℝ) (hc : Route.cost R M+2*U.card ≤ C)
    (ℓ : support D → Fin m) (hs : ∀ e : support D, e.val ∉ U → stepBack (ℓ e) (ℓ₀ e)) :
    legal F.sub hm C ℓ := by
  obtain ⟨n,W,K,σ,rfl,hw,hm',hk,hv⟩ := h
  intro L hL
  let A := (Route.distinct W).filter fun e => e ∈ B
  have he : Route.distinct W = support W.support := Route.distinct_eq W
  have hsize : (Route.distinct W).card ≤ 200*m := by rwa [he]
  have hb := Route.stamp_bound W Reg B hw hm hsize (stampedOfEdgeFun hm W.support L)
    rfl (A ∪ U) K hk σ hm'
  have hd : ∀ e ∈ W.support.edgeSet, e ∉ A ∪ U → ∀ a,
      (stampedOfEdgeFun hm W.support L).stamp e = some a →
      |((a:ℕ):ℝ)-(σ (K e):ℕ)| ≤ 1 := by
    intro e hx ha a hst
    have he' : e ∈ support W.support := (Set.Finite.mem_toFinset _).mpr hx
    have hA : e ∉ B := fun h => ha (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨he.symm ▸ he',h⟩))
    have hD : e ∈ support D := by_contra (fun h => hA ((F.outside _ he').mp h))
    have hu : e ∉ U := fun h => ha (Finset.mem_union_right _ h)
    have hh : L ⟨e,he'⟩ = a := by
      simp only [stampedOfEdgeFun,stampedOfFun,hx,↓reduceIte,Option.some.injEq] at hst
      simpa only [dite_eq_left_iff,he',↓reduceDIte] using hst
    rw [← hh,hL ⟨e,hD⟩,hv ⟨e,hD⟩]
    exact (hs _ hu).dist
  have hu := Finset.card_union_le A U
  have hj : ((A ∪ U).card:ℝ) ≤ R + (U.card:ℝ) := by
    exact_mod_cast hu.trans (Nat.add_le_add_right hw.binary U.card)
  unfold Route.cost at hc
  linarith only [hc,hj,hb hd]

end
end NewtonI.Words

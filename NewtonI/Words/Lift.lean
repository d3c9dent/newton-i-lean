import NewtonI.Words.Shifted

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

namespace Lift
variable [DecidableEq E] {A D : Finset E} {m : ℕ}
abbrev Split (A D : Finset E) (m : ℕ) := (A → Fin m) × ((D \ A : Finset E) → Fin m)
def merge (p : Split A D m) (e : D) :=
  if he : e.val ∈ A then p.1 ⟨e.val,he⟩ else p.2 ⟨e.val,Finset.mem_sdiff.mpr ⟨e.2,he⟩⟩
lemma in_first (h : A ⊆ D) (p : Split A D m) (e : A) :
    merge p ⟨e.val,h e.2⟩ = p.1 e := by simp [merge,e.2]
lemma in_last (p : Split A D m) (e : (D \ A : Finset E)) :
    merge p ⟨e.val,Finset.sdiff_subset e.2⟩ = p.2 e := by simp [merge,(Finset.mem_sdiff.mp e.2).2]
lemma inj (h : A ⊆ D) : Injective (merge (m:=m) (A:=A) (D:=D)) := by
  intro p q he
  apply Prod.ext
  · funext e
    rw [← in_first h,← in_first h q,he]
  funext e
  rw [← in_last,← in_last q,he]

def mass (w : E → Fin m → ℝ) (ℓ : D → Fin m) := ∏ e : D, w e.val (ℓ e)
lemma mass_split (h : A ⊆ D) (w : E → Fin m → ℝ) (p : Split A D m) :
    mass w (merge p) = mass w p.1 * mass w p.2 := by
  let v (e : E) := if he : e ∈ D then w e (merge p ⟨e,he⟩) else 0
  have hp : mass w (merge p) = ∏ e ∈ D, v e := by
    rw [← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl (fun e _ => by simp [v,e.2])
  have h₁ : mass w p.1 = ∏ e ∈ A, v e := by
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [v,h e.2,in_first h p e]
  have h₂ : mass w p.2 = ∏ e ∈ D \ A, v e := by
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [v,Finset.sdiff_subset e.2,in_last p e]
  rw [hp,h₁,h₂,mul_comm,Finset.prod_sdiff h]
end Lift

end
end NewtonI.Words

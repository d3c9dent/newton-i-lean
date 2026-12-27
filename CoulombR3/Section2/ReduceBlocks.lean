import CoulombR3.Section2.ReduceExterior
import CoulombR3.Section2.ReduceChord
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {W E : Type} [Fintype W] [Fintype E]
def deg (l r : E → W) (x : W) : ℕ :=
  ∑ e, ((if l e = x then 1 else 0) + (if r e = x then 1 else 0))

lemma hand (l r : E → W) : ∑ x, deg l r x = 2*Fintype.card E := by
  unfold deg
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib,mul_comm]

def good (l r : E → W) (root : Option W) (x : W) := root ≠ some x ∧ deg l r x = 2

def exceptional (l r : E → W) (root : Option W) :=
  Finset.univ.filter fun e => ¬(good l r root (l e) ∧ good l r root (r e))

lemma exceptional_bound (l r : E → W) (root : Option W) {d : ℕ}
    (rank : Fintype.card E + 1 = Fintype.card W + d)
    (core : ∀ x, root ≠ some x → 2 ≤ deg l r x)
    (pos : ∀ x, 1 ≤ deg l r x) :
    (exceptional l r root).card ≤ 6*d ∧
    (root = none → d = 1 → exceptional l r root = ∅) := by
  let B := fun x => if good l r root x then 0 else 1
  have cost : (exceptional l r root).card ≤ ∑ x, B x * deg l r x := by
    unfold deg
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold exceptional
    have z (S : Finset E) : S.card = ∑ _e ∈ S, (1:ℕ) := by simp
    rw [z,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro e _
    simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    unfold B
    split_ifs <;> simp_all
  have bd (x : W) : B x * deg l r x + 6 ≤ 3 * deg l r x +
      (if root = some x then 4 else 0) := by
    by_cases h : root = some x
    · simp [B,good,h]; have := pos x; omega
    · have := core x h
      by_cases u : deg l r x = 2 <;> simp [B,good,h,u] <;> omega
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => bd x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hand] at sum
  cases root with
  | none =>
    simp at sum
    constructor
    · omega
    · intro _ h
      exact Finset.card_eq_zero.mp (by omega)
  | some z =>
    simp at sum
    exact ⟨by omega,by simp⟩

def Linked (l r : E → W) := ∀ S : Set W, S.Nonempty →
    (∀ e, l e ∈ S ↔ r e ∈ S) → S = univ

lemma color_count {C : Type} (l r : E → W) (link : Linked l r)
    (X : Finset E) (f : W → C) (same : ∀ e ∉ X, f (l e) = f (r e))
    (x : W) :
    (Finset.univ.image f).card ≤ X.card+1 := by
  induction X using Finset.induction_on generalizing f with
  | empty =>
    have all := link {y | f y = f x} ⟨x,rfl⟩ (fun e => by simp [same e (by simp)])
    have sub : Finset.univ.image f ⊆ {f x} := by
      intro c hc
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_singleton.mpr (show y ∈ {y | f y = f x} from all.symm ▸ mem_univ y)
    exact (Finset.card_le_card sub).trans (by simp)
  | @insert e S he ih =>
    let F := fun y => if f y = f (l e) then f (r e) else f y
    have closed (i : E) (hi : i ∉ S) : F (l i) = F (r i) := by
      by_cases h : i = e
      · subst i; simp [F]
      · simp [F,same i (by simp [h,hi])]
    have sub : Finset.univ.image f ⊆ insert (f (l e)) (Finset.univ.image F) := by
      intro c hc
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hc
      by_cases eq : f y = f (l e)
      · exact Finset.mem_insert.mpr (.inl eq)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,if_neg eq⟩)
    rw [Finset.card_insert_of_notMem he]
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans
      (Nat.add_le_add_right (ih F closed) _))

theorem block_count {C : Type} (l r : E → W) (root : Option W) {d m : ℕ}
    (rank : Fintype.card E + 1 = Fintype.card W + d)
    (core : ∀ x, root ≠ some x → 2 ≤ deg l r x)
    (pos : ∀ x, 1 ≤ deg l r x) (link : Linked l r)
    (f : W → C) (same : ∀ e, good l r root (l e) → good l r root (r e) →
      f (l e) = f (r e))
    (fiber : ∀ c, (Finset.univ.filter fun x => f x = c).card ≤ m) :
    Fintype.card W ≤ (6*d+1)*m := by
  cases isEmpty_or_nonempty W with
  | inl h => simp
  | inr h =>
    obtain ⟨x⟩ := h
    have col := color_count l r link (exceptional l r root) f (by
      intro e he
      simp only [exceptional,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at he
      exact same e he.1 he.2) x
    have ex := (exceptional_bound l r root rank core pos).1
    calc
      _ = ∑ c ∈ Finset.univ.image f, (Finset.univ.filter fun x => f x = c).card := by
        simpa using (Finset.card_eq_sum_card_image (s:=Finset.univ) f)
      _ ≤ ∑ _c ∈ Finset.univ.image f, m := Finset.sum_le_sum (fun c _ => fiber c)
      _ = (Finset.univ.image f).card*m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (col.trans (Nat.add_le_add_right ex _))

theorem heavy_blocks (l r : E → W) (root : Option W) {d : ℕ}
    (rank : Fintype.card E + 1 = Fintype.card W + d)
    (core : ∀ x, root ≠ some x → 2 ≤ deg l r x)
    (pos : ∀ x, 1 ≤ deg l r x) (link : Linked l r)
    {N b δ : ℝ} (hn : 1 < N) (hb : 0 < b) (hd : 0 < δ) (hu : δ < 1/10)
    (w : Sym2 V → ℝ) (i : W ↪ V)
    (same : ∀ e, good l r root (l e) → good l r root (r e) →
      (Sync.above G w (N^b)).Reachable (i (l e)) (i (r e)))
    (tree : ∀ H : G.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/b⌉₊+1 →
      ∏ e ∈ edges H, w e ≤ N^(1+δ)) :
    Fintype.card W ≤ (6*d+1)*⌈2/b⌉₊ := by
  let D := Sync.above G w (N^b)
  refine block_count l r root rank core pos link (fun x => D.connectedComponentMk (i x))
    (fun e a c => ConnectedComponent.sound (same e a c)) ?_
  intro c
  have sz := Sync.component_small (D:=G) (k:=⌈2/b⌉₊+1) hn hb (by linarith : -1 < δ)
    (by rw [Nat.add_sub_cancel]; linarith [(div_le_iff₀ hb).mp (Nat.le_ceil (2/b))]) w tree c
  let S := Finset.univ.filter (fun x => D.connectedComponentMk (i x) = c)
  have sub : S.map i ⊆ c.supp.toFinite.toFinset := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hx).2
  have hh := Finset.card_le_card sub
  rw [Finset.card_map,← Set.ncard_eq_toFinset_card] at hh
  exact hh.trans (Nat.le_of_lt_succ sz)

lemma lifted_size {g d v : ℕ} {b : ℝ} (hb : 0 < b) (hu : b < 1)
    (rank : d < g) (sz : v ≤ (6*d+1)*⌈2/b⌉₊) :
    2*v+d-1 < Sync.size g b := by
  have u : (v:ℝ) ≤ (6*(d:ℝ)+1)*(⌈2/b⌉₊:ℝ) := by exact_mod_cast sz
  have m := Nat.ceil_lt_add_one (show 0 ≤ 2/b by positivity)
  have t : (⌈2/b⌉₊:ℝ)*b < 3 := by
    have h := mul_lt_mul_of_pos_right m hb
    rw [add_mul,div_mul_cancel₀ _ hb.ne'] at h
    linarith
  have h : (v:ℝ)*b ≤ (6*(d:ℝ)+1)*3 := by
    apply (mul_le_mul_of_nonneg_right u hb.le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left t.le (by positivity)
  have dg : (d:ℝ) < g := by exact_mod_cast rank
  have big : (2*(v:ℝ)+d)*b < 10^4*((g:ℝ)+1)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) d,mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α:=ℝ) d)]
  have j : 2*v+d < Sync.size g b := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    exact ((lt_div_iff₀ hb).mpr big).trans_le (Nat.le_ceil _)
  omega
end Blocks

end
end CoulombR3.Section2.Reduction




import CoulombR3.Section2.ReduceRoots
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {W E C : Type} [Fintype W] [Fintype E] {l r : E → W} {root : Option W}
def Sparse (l r : E → W) (U : Finset E) :=
  ∀ (X : Finset E) (Y : Finset W), X ⊆ U → Y.Nonempty →
    (∀ e ∈ X, l e ∈ Y ∧ r e ∈ Y) → X.card < Y.card
def meets (l r : E → W) (f : W → C) (c : C) (e : E) := f (l e) = c ∨ f (r e) = c

lemma last_cut {S U : Finset E} {e : E} (core : Core l r root S) (m : e ∈ S)
    (sp : Sparse l r U) (f : W → C) (c : C) (away : ∀ v, root = some v → f v ≠ c)
    (touch : meets l r f c e) (cross : f (l e) ≠ f (r e))
    (last : ∀ i ∈ S.erase e, meets l r f c i → i ∈ U)
    (mono : ∀ i ∈ U, f (l i) = f (r i)) : False := by
  let Y := Finset.univ.filter fun v => f v = c ∧ ∃ i ∈ S, touches l r i v
  let X := (S.erase e).filter (meets l r f c)
  have ne : Y.Nonempty := by
    rcases touch with a|a
    · exact ⟨l e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,e,m,Or.inl rfl⟩⟩
    exact ⟨r e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,e,m,Or.inr rfl⟩⟩
  have sub : X ⊆ U := by
    intro i hi
    exact last i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have sz := sp X Y sub ne (by
    intro i hi
    have a := mono i (sub hi)
    obtain ⟨h,t⟩ := Finset.mem_filter.mp hi
    have p := Finset.mem_of_mem_erase h
    unfold meets at t
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by grind,i,p,Or.inl rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by grind,i,p,Or.inr rfl⟩⟩)
  have low : 2*Y.card ≤ ∑ v ∈ Y, degAt l r S v := by
    have b (v) (hv : v ∈ Y) : 2 ≤ degAt l r S v := by
      obtain ⟨_,eq,i,hi,h⟩ := Finset.mem_filter.mp hv
      exact core i hi v h (fun a => away v a eq)
    simpa [mul_comm] using Finset.sum_le_sum b
  unfold degAt at low
  rw [Finset.sum_comm] at low
  let t : E → ℕ := fun i => (if l i ∈ Y then 1 else 0) + (if r i ∈ Y then 1 else 0)
  have u : 2*Y.card ≤ ∑ i ∈ S, t i := by
    simpa [t,Finset.sum_add_distrib,Finset.sum_ite_eq] using low
  rw [← Finset.sum_erase_add _ _ m] at u
  have endcost : t e ≤ 1 := by
    have n : ¬ (l e ∈ Y ∧ r e ∈ Y) := fun h => cross
      ((Finset.mem_filter.mp h.1).2.1.trans (Finset.mem_filter.mp h.2).2.1.symm)
    unfold t
    split_ifs <;> first | omega | tauto
  have b : (∑ i ∈ S.erase e, t i) ≤ X.card * 2 := by
    have z : X.card * 2 = ∑ _i ∈ X, (2:ℕ) := by simp
    rw [z]
    unfold X
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i hi
    by_cases a : meets l r f c i
    · rw [if_pos a]; unfold t; split_ifs <;> omega
    · have no : l i ∉ Y := fun h => a (.inl (Finset.mem_filter.mp h).2.1)
      have no' : r i ∉ Y := fun h => a (.inr (Finset.mem_filter.mp h).2.1)
      simp [t,a,no,no']
  omega

lemma no_cross {S K U : Finset E} {w : E → ℝ} {a b : ℕ → ℝ} {i : ℕ} {D R}
    (run : Run l r root w a b i S D R K)
    (sp : Sparse l r U) (f : W → C) (c : C) (away : ∀ v, root = some v → f v ≠ c)
    (mono : ∀ i ∈ U, f (l i) = f (r i)) (terminal : ∀ i ∈ K, f (l i) = f (r i))
    (free : ∀ i, meets l r f c i → f (l i) = f (r i) → i ∈ U)
    (kept : ∀ i ∈ S, i ∉ D → i ∉ K → i ∈ U) :
    ∀ i ∈ S, meets l r f c i → i ∈ U := by
  induction run with
  | done _ _ => exact fun i hi h => free i h (terminal i hi)
  | @next S i e J K L D R core step p run ih =>
    have sub := (prune_order p).1
    have mem := (run_spec run).2.2.2.2.1
    have kj := (prune_order (run_spec run).2.2.2.2.2).1.trans Finset.sdiff_subset
    have prev := ih terminal (fun x hx hn hk => kept x (Finset.mem_of_mem_erase (sub hx))
      (by simp [hn,(Finset.mem_erase.mp (sub hx)).1]) hk)
    have last (x) (hx : x ∈ S.erase e) (h : meets l r f c x) : x ∈ U := by
      by_cases u : x ∈ J
      · exact prev x u h
      have n : x ∉ D := fun m => u (mem x m)
      exact kept x (Finset.mem_of_mem_erase hx) (by simp [n,(Finset.mem_erase.mp hx).1])
        (fun m => u (kj m))
    intro x hx h
    by_cases eq : x = e
    · subst x
      exact free _ h (Classical.byContradiction fun bad => last_cut core hx sp f c away h bad last mono)
    exact last _ (Finset.mem_erase.mpr ⟨eq,hx⟩) h

theorem charged_bound [Fintype C] (l r : E → W) (link : Linked l r)
    (root : Option W) (U : Finset E) (sp : Sparse l r U)
    (f : W → C) (onto : Function.Surjective f) (mono : ∀ i ∈ U, f (l i) = f (r i))
    {S K : Finset E} {w : E → ℝ} {a b : ℕ → ℝ} {i : ℕ} {D R}
    (run : Run l r root w a b i S D R K)
    (terminal : ∀ i ∈ K, f (l i) = f (r i))
    (kept : ∀ i, i ∉ D → i ∉ K → i ∈ U)
    (x : W) (hx : ∀ y, root = some y → y = x)
    (num : U.card + Fintype.card C = Fintype.card W) :
    Fintype.card E - U.card ≤ 2*(Fintype.card E+1-Fintype.card W) := by
  let X := Finset.univ.filter (fun e => f (l e) ≠ f (r e))
  let Y := Finset.univ.filter (fun e => e ∉ U ∧ f (l e) = f (r e))
  have covers : (Finset.univ : Finset C) ⊆ insert (f x) (Y.image (fun e => f (l e))) := by
    intro c hc
    by_contra miss
    rw [Finset.mem_insert,not_or] at miss
    have n := miss
    have away : ∀ v, root = some v → f v ≠ c := fun v h => by rw [hx v h]; exact Ne.symm n.1
    have free (e) (t : meets l r f c e) (h : f (l e) = f (r e)) : e ∈ U := by
      by_contra z
      exact n.2 (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,h⟩,
        t.elim id (fun u => h.trans u)⟩)
    have nc := no_cross run sp f c away mono terminal free (fun i _ => kept i)
    obtain ⟨y,hy⟩ := onto c
    have all := link {y | f y = c} ⟨y,hy⟩ (by
      intro e
      have h : meets l r f c e → f (l e) = f (r e) := by
        intro t
        by_cases m : e ∈ S
        · exact mono _ (nc e m t)
        by_cases u : e ∈ K
        · exact terminal e u
        exact mono _ (kept e (fun q => m ((run_spec run).2.2.2.2.1 e q)) u)
      exact ⟨fun a => (h (.inl a)).symm.trans a,fun a => (h (.inr a)).trans a⟩)
    exact n.1 (show f x = c from show x ∈ {y | f y = c} from all.symm ▸ mem_univ x).symm
  have b := (Finset.card_le_card covers).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right Finset.card_image_le _))
  rw [Finset.card_univ] at b
  have a' := color_count l r link X f (fun e h => by simpa [X] using h) x
  rw [show Finset.univ.image f = Finset.univ by
        ext z; simp [onto z],Finset.card_univ] at a'
  have dis : Disjoint X Y := by simp [X,Y,Finset.disjoint_left]; grind
  have eq : X ∪ Y = Finset.univ \ U := by
    ext e; simp [X,Y]; have := mono e; tauto
  have cnt := Finset.card_union_of_disjoint dis
  rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at cnt
  omega
end Blocks

end
end CoulombR3.Section2.Reduction



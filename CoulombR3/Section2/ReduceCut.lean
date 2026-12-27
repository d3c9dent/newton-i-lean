import CoulombR3.Section2.ReduceMulti
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {W E C : Type} [Fintype W] [Fintype E] {l r : E → W} {root : Option W}
lemma run_cut {S K U : Finset E} {w : E → ℝ} {a b : ℕ → ℝ} {i : ℕ} {D R}
    (run : Run l r root w a b i S D R K)
    (sp : Sparse l r U) (f : W → C) (c : C) (away : ∀ v, root = some v → f v ≠ c)
    (mono : ∀ i ∈ U, f (l i) = f (r i)) (terminal : ∀ i ∈ K, meets l r f c i → i ∈ U)
    (free : ∀ i, meets l r f c i → f (l i) = f (r i) → i ∈ U)
    (kept : ∀ i ∈ S, i ∉ D → i ∉ K → i ∈ U) :
    ∀ i ∈ S, meets l r f c i → i ∈ U := by
  induction run with
  | done _ _ => exact terminal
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

theorem cut_bound [Fintype C] (l r : E → W) (link : Linked l r)
    (root : Option W) (U : Finset E) (sp : Sparse l r U)
    (f : W → C) (onto : Function.Surjective f) (mono : ∀ i ∈ U, f (l i) = f (r i))
    (cut : ∀ c, (∀ v, root = some v → f v ≠ c) →
      (∀ i, meets l r f c i → f (l i) = f (r i) → i ∈ U) →
      ∀ i, meets l r f c i → i ∈ U)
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
    have nc := cut c away free
    obtain ⟨y,hy⟩ := onto c
    have all := link {y | f y = c} ⟨y,hy⟩ (by
      intro e
      have h : meets l r f c e → f (l e) = f (r e) := by
        intro t
        exact mono _ (nc e t)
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

variable {D M : SimpleGraph V}
local instance (priority := high) traceEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

lemma local_forest {H : SimpleGraph V}
    (loc : ∀ x, ∃ F : SimpleGraph V, F.IsAcyclic ∧
      ∀ u v, H.Reachable x u → H.Adj u v → F.Adj u v) : H.IsAcyclic := by
  rw [isAcyclic_iff_forall_isBridge]
  intro e
  induction e using Sym2.inductionOn
  rename_i x y
  
  intro a
  obtain ⟨F,ac,h⟩ := loc x
  apply isBridge_iff.mpr
  rintro ⟨p⟩
  apply isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp ac (h x y .rfl a))
  suffices ∀ {u v}, ∀ q : (H.deleteEdges {s(x,y)}).Walk u v, H.Reachable x u →
      (F.deleteEdges {s(x,y)}).Reachable u v from this p .rfl
  intro u v q
  induction q with
  | nil => exact fun _ => .rfl
  | @cons i j k b _ ih =>
    intro r
    rw [deleteEdges_adj] at b
    have m : (F.deleteEdges {s(x,y)}).Adj i j :=
      (deleteEdges_adj ..).mpr ⟨h _ _ r b.1,b.2⟩
    exact m.reachable.trans (ih (r.trans b.1.reachable))

lemma freeze {K B T U : Finset (Live D M)} (cl : ClosedPart left right K B)
    (t : T ⊆ B) (u : U ⊆ K \ B) (atree : (liftGraph T).IsAcyclic)
    (au : (liftGraph U).IsAcyclic) : (liftGraph (T ∪ U)).IsAcyclic := by
  let P (x : V) := ∃ e ∈ B, touches left right e (M.connectedComponentMk x)
  have step {x y} (h : (liftGraph (T ∪ U)).Adj x y) :
      (P x ↔ P y) ∧ (P x → (liftGraph T).Adj x y) ∧ (¬ P x → (liftGraph U).Adj x y) := by
    rw [liftGraph,sup_adj,fromEdgeSet_adj] at h
    rcases h with m|⟨⟨e,he,eq⟩,_⟩
    · exact ⟨by unfold P; rw [ConnectedComponent.sound m.reachable],
        fun _ => (show M ≤ liftGraph T from le_sup_left) m,
        fun _ => (show M ≤ liftGraph U from le_sup_left) m⟩
    have ends' := (ends_eq e.val).trans eq
    have both : touches left right e (M.connectedComponentMk x) ∧
        touches left right e (M.connectedComponentMk y) := by
      unfold touches left right
      rw [Sym2.eq_iff] at ends'
      grind
    rcases Finset.mem_union.mp he with a|a
    · have px : P x := ⟨_,t a,both.1⟩
      have py : P y := ⟨_,t a,both.2⟩
      exact ⟨iff_of_true px py,fun _ => lift_adj a eq.symm,fun n => (n px).elim⟩
    obtain ⟨k,n⟩ := Finset.mem_sdiff.mp (u a)
    have no (z) (hz : touches left right e (M.connectedComponentMk z)) : ¬ P z := by
      rintro ⟨f,hf,b⟩
      exact n (cl.2 f hf _ b e k hz)
    exact ⟨iff_of_false (no x both.1) (no y both.2),fun p => (no x both.1 p).elim,
      fun _ => lift_adj a eq.symm⟩
  apply local_forest
  intro x
  have same {v} (r : (liftGraph (T ∪ U)).Reachable x v) : P x ↔ P v := by
    obtain ⟨p⟩ := r
    induction p with
    | nil => exact Iff.rfl
    | cons a _ ih => exact (step a).1.trans ih
  by_cases px : P x
  · exact ⟨_,atree,fun _ _ r h => (step h).2.1 ((same r).mp px)⟩
  exact ⟨_,au,fun _ _ r h => (step h).2.2 (fun b => px ((same r).mpr b))⟩
end Blocks
end
end CoulombR3.Section2.Reduction




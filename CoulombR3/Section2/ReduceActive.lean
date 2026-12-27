import CoulombR3.Section2.ReduceSeedTrace
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) activeEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

def active (K : Finset (Live D M)) :=
  Finset.univ.filter fun v => ∃ e ∈ K, touches left right e v

lemma active_iff {v : M.ConnectedComponent} :
    v ∈ active K ↔ ∃ e ∈ K, touches left right e v := by simp [active]

def al (e : K) : active K :=
  ⟨left e.val,active_iff.mpr ⟨_,e.property,.inl rfl⟩⟩
def ar (e : K) : active K :=
  ⟨right e.val,active_iff.mpr ⟨_,e.property,.inr rfl⟩⟩

lemma active_deg (v : active K) : deg (al (K:=K)) ar v = degAt left right K v.val := by
  unfold deg degAt
  rw [← Finset.sum_attach K]
  exact Finset.sum_congr rfl fun e _ => by simp [al,ar,Subtype.ext_iff]

lemma chain_constant {C : Type} (f : M.ConnectedComponent → C)
    (same : ∀ e ∈ K, f (left e) = f (right e)) {e g : Live D M} (p : EdgeChain left right K e g) :
    f (left e) = f (left g) := by
  induction p with
  | refl => rfl
  | @tail i j p h ih =>
    obtain ⟨a,b,v,u,t⟩ := h
    have x := same i a
    have y := same j b
    unfold touches at u t
    grind

lemma active_link (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f) :
    Linked (al (K:=K)) ar := by
  intro S ne closed
  let P (x : M.ConnectedComponent) := ∃ v ∈ S, v.val = x
  have same (e) (he : e ∈ K) : P (left e) = P (right e) := by
    have aux (v : active K) : P v.val ↔ v ∈ S :=
      ⟨fun ⟨u,h,q⟩ => (Subtype.ext q : u = v) ▸ h,fun h => ⟨v,h,rfl⟩⟩
    exact propext ((aux (al ⟨e,he⟩)).trans ((closed ⟨e,he⟩).trans (aux (ar ⟨e,he⟩)).symm))
  obtain ⟨e,he,h⟩ := link
  have const (v : active K) : P (left e) = P v.val := by
    obtain ⟨f,hf,t⟩ := active_iff.mp v.property
    have a := chain_constant P same (h f hf)
    rcases t with u|u
    · exact a.trans (congrArg P u)
    exact a.trans ((same f hf).trans (congrArg P u))
  obtain ⟨x,hx⟩ := ne
  apply Set.eq_univ_of_forall
  intro y
  have py : P y.val := by rw [← const y,const x]; exact ⟨x,hx,rfl⟩
  obtain ⟨u,hu,eq⟩ := py
  exact (Subtype.ext eq : u = y) ▸ hu

lemma active_color (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    {x : Live D M} (hx : x ∈ K) (v : active K) :
    color K v.val = color K (left x) := by
  obtain ⟨e,_,h⟩ := link
  obtain ⟨f,hf,t⟩ := active_iff.mp v.property
  have a := chain_constant (color K) (fun i => mono_color i) (h f hf)
  have b := chain_constant (color K) (fun i => mono_color i) (h x hx)
  have c := mono_color f hf
  unfold touches at t
  grind

def pick (v : M.ConnectedComponent) := v.nonempty_supp.choose
lemma pick_eq (v : M.ConnectedComponent) : M.connectedComponentMk (pick v) = v :=
  v.nonempty_supp.choose_spec

lemma active_lift (sub : M ≤ D) (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    {x : Live D M} (hx : x ∈ K) (u : V) :
    u ∈ (liftedComponent sub K (ends x.val).1).verts ↔ M.connectedComponentMk u ∈ active K := by
  constructor
  · intro hu
    have r : (liftGraph K).Reachable (ends x.val).1 u := (ConnectedComponent.exact hu).symm
    obtain ⟨p⟩ := r
    have start : M.connectedComponentMk (ends x.val).1 ∈ active K :=
      (al (K:=K) ⟨x,hx⟩).property
    suffices ∀ {i j}, (liftGraph K).Walk i j → M.connectedComponentMk i ∈ active K →
        M.connectedComponentMk j ∈ active K from this p start
    intro i j q
    induction q with
    | nil => exact id
    | @cons i j k a q ih =>
      intro m
      apply ih
      rw [liftGraph,sup_adj,fromEdgeSet_adj] at a
      rcases a with b|⟨⟨e,h,eq⟩,_⟩
      · rwa [← ConnectedComponent.sound b.reachable]
      apply active_iff.mpr
      refine ⟨e,h,?_⟩
      have z := Sym2.eq_iff.mp ((ends_eq e.val).trans eq)
      unfold touches left right
      grind
  exact fun m => active_color link hx ⟨_,m⟩

lemma active_counts (sub : M ≤ D) (mt : Matching M)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    {x : Live D M} (hx : x ∈ K) :
    let A := liftedComponent sub K (ends x.val).1
    A.verts.ncard ≤ 2*(active K).card ∧ K.card + 1 ≤ (active K).card + graphNullity A.coe := by
  intro A
  let P := M.connectedComponentMk
  let Z := pick '' (↑(active K) : Set M.ConnectedComponent)
  have z : Z ⊆ A.verts := by
    rintro _ ⟨v,hv,rfl⟩
    rw [show A = _ from rfl,active_lift sub link hx,pick_eq]
    exact hv
  have nz : Z.ncard = (active K).card := by
    rw [Set.ncard_image_of_injective _ (show Function.Injective (pick (M:=M)) from
      Function.LeftInverse.injective pick_eq),Set.ncard_coe_finset]
  let Y := A.verts \ Z
  have extra (u) (hu : u ∈ Y) : M.Adj u (pick (P u)) := by
    rcases pair_reach mt (ConnectedComponent.exact (pick_eq (P u)).symm) with h|h
    · exact False.elim (hu.2 ⟨P u,(active_lift sub link hx u).mp hu.1,h.symm⟩)
    exact h
  have card : Y.ncard + Z.ncard = A.verts.ncard := by
    exact Set.ncard_sdiff_add_ncard_of_subset z
  have small : Y.ncard ≤ (active K).card := by
    have inj : Set.InjOn P Y := by
      intro u hu v hv eq
      have m := (extra u hu).symm
      rw [eq] at m
      exact mt _ _ _ m (extra v hv).symm
    rw [← Set.ncard_coe_finset,← inj.ncard_image]
    exact Set.ncard_le_ncard (Set.image_subset_iff.mpr fun u h => (active_lift sub link hx u).mp h.1)
  let g (u : V) := s(u,pick (P u))
  have inj : Set.InjOn g Y := by
    intro u hu v hv eq
    rcases Sym2.eq_iff.mp eq with a|a
    · exact a.1
    exact False.elim (hu.2 ⟨P v,(active_lift sub link hx v).mp hv.1,a.1.symm⟩)
  let F := (fun e : Live D M => e.val) '' (↑K : Set (Live D M))
  have le : F ∪ g '' Y ⊆ A.edgeSet := by
    rintro _ (⟨e,h,rfl⟩|⟨u,hu,rfl⟩)
    · change e.val ∈ A.edgeSet
      rw [← ends_eq e.val]
      exact (show A.Adj (ends e.val).1 (ends e.val).2 from
        ⟨active_color link hx (al ⟨e,h⟩),active_color link hx (ar ⟨e,h⟩),lift_adj h (ends_eq _)⟩)
    exact (show A.Adj u (pick (P u)) from
      ⟨hu.1,z ⟨P u,(active_lift sub link hx u).mp hu.1,rfl⟩,Or.inl (extra u hu)⟩)
  have dis : Disjoint F (g '' Y) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e,_,rfl⟩ ⟨u,hu,eq⟩
    change g u = e.val at eq
    exact e.property.2 (eq ▸ (show g u ∈ M.edgeSet from extra u hu))
  have n := Set.ncard_le_ncard le
  unfold F at n dis
  rw [Set.ncard_union_eq dis,Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset,inj.ncard_image] at n
  have con : A.Connected :=
    ⟨((liftGraph K).connectedComponentMk (ends x.val).1).connected_toSubgraph.coe⟩
  unfold graphNullity
  rw [coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr con.coe,Nat.card_coe_set_eq]
  omega
end Blocks
end
end CoulombR3.Section2.Reduction



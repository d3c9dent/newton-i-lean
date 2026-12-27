import NewtonI.Branches.Links

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Branches
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 Physical Physical.Trial Timing
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {n : ℕ} {i j k x y : Fin n} {σ τ : Finset (Arm n)} {a b : Arm n}

def draw (h : IsArmFamily i σ) : (Complete n).Subgraph where
  verts := ↑(sites i σ)
  Adj x y := s(x,y) ∈ allLinks i σ
  adj_sub := by
    intro x y he
    obtain ⟨a,ha,ea⟩ := Finset.mem_biUnion.mp he
    exact (endpoints (h.1 _ ha) ea).1
  edge_vert := by
    intro x y he
    obtain ⟨a,ha,ea⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_insert.mpr ((endpoints (h.1 _ ha) ea).2.1.imp_right
      (fun hx => Finset.mem_biUnion.mpr ⟨_,ha,hx⟩))
  symm.symm := by
    intro x y he
    rwa [Sym2.eq_swap]

lemma draw_edges (h : IsArmFamily i σ) : (draw h).edgeSet = ↑(allLinks i σ) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => exact Subgraph.mem_edgeSet

lemma draw_count (h : IsArmFamily i σ) : (draw h).edgeSet.ncard = (allLinks i σ).card :=
  by rw [draw_edges,Set.ncard_coe_finset]

lemma draw_finite (h : IsArmFamily i σ) :
    (Set.toFinite (draw h).edgeSet).toFinset = allLinks i σ := by
  ext
  rw [Set.Finite.mem_toFinset,draw_edges]
  rfl

def root (h : IsArmFamily i σ) : (draw h).verts := ⟨i,Finset.mem_insert_self ..⟩

lemma nearby (h : IsArmFamily i σ) (v : (draw h).verts) :
    ∃ p : (draw h).coe.Walk (root h) v, p.length ≤ 2 := by
  rcases v with ⟨v,hv⟩
  rcases Finset.mem_insert.mp (show v ∈ sites i σ from hv) with rfl|hu
  · exact ⟨.nil,by change 0 ≤ (2:ℕ); decide⟩
  obtain ⟨a,ha,hv'⟩ := Finset.mem_biUnion.mp hu
  have near (h₁ : s(i,v) ∈ links i a) :
      ∃ p : (draw h).coe.Walk (root h) ⟨v,hv⟩, p.length ≤ 2 :=
    ⟨.cons (show (draw h).coe.Adj (root h) ⟨v,hv⟩ from Finset.mem_biUnion.mpr ⟨_,ha,h₁⟩) .nil,by change 1 ≤ (2:ℕ);decide⟩
  rcases a with j|⟨j,k⟩
  · have eq : v = j := Finset.mem_singleton.mp hv'
    apply near
    simp [links,eq]
  rcases Finset.mem_insert.mp hv' with eq|eq
  · apply near
    simp [links,eq]
  have eq' : v = k := Finset.mem_singleton.mp eq
  let u : (draw h).verts :=
    ⟨j,Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr ⟨_,ha,by simp [Arm.vertices]⟩))⟩
  have e₁ : (draw h).coe.Adj (root h) u := show s(i,j) ∈ allLinks i σ from
    Finset.mem_biUnion.mpr ⟨_,ha,by simp [links]⟩
  have e₂ : (draw h).coe.Adj u ⟨v,hv⟩ := show s(j,v) ∈ allLinks i σ from
    Finset.mem_biUnion.mpr ⟨_,ha,by simp [links,eq']⟩
  exact ⟨.cons e₁ (.cons e₂ .nil),le_rfl⟩

lemma draw_tree (h : IsArmFamily i σ) : (draw h).coe.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  constructor
  · exact (connected_iff_exists_forall_reachable _).mpr
      ⟨root h,fun v => ⟨(nearby h v).choose⟩⟩
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard,draw_count,count h]
  change _ = (↑(sites i σ) : Set (Fin n)).ncard
  rw [Set.ncard_coe_finset,sites,Finset.card_insert_of_notMem (no_root h)]

lemma draw_short (h : IsArmFamily i σ) (v : (draw h).verts) :
    (draw h).coe.dist (root h) v ≤ 2 :=
  (SimpleGraph.dist_le (nearby h v).choose).trans (nearby h v).choose_spec

end
end NewtonI.Branches

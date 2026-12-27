import CoulombR3.Section2.RoughIntegrationOrder

/-! Ordered ordinary cuts along the four-edge segments in the packed bands. -/

open SimpleGraph Set

namespace CoulombR3.Section2

/-- Hard pins are a matching, so an outward four-edge segment has two
ordinary edges separated by at most one edge. -/
theorem roughFour_choose_ordinary (hard : Fin 4 → Prop)
    (hm : ∀ (i j : Fin 4), j.val = i.val + 1 → hard i → ¬hard j) :
    ∃ i j : Fin 4, ¬hard i ∧ ¬hard j ∧ i.val < j.val ∧ j.val ≤ i.val + 2 := by
  classical
  by_cases h₁ : hard 1
  · exact ⟨0, 2, fun h₀ => hm 0 1 (by decide) h₀ h₁, hm 1 2 (by decide) h₁,
      by decide, by decide⟩
  · by_cases h₂ : hard 2
    · exact ⟨1, 3, h₁, hm 2 3 (by decide) h₂, by decide, by decide⟩
    · exact ⟨1, 2, h₁, h₂, by decide, by decide⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An oriented four-edge band segment, with root-facing entrance.
The ancestor requirement records the rooted orientation of the walk. -/
structure RoughOutwardFour (D : SimpleGraph V) (hD : D.IsTree) (root : V) where
  first : V
  last : V
  walk : D.Walk first last
  length_eq : walk.length = 4
  rooted : D.dist root last = D.dist root first + 4

namespace RoughOutwardFour

variable {D : SimpleGraph V} {hD : D.IsTree} {root : V}

theorem first_ancestor (S : RoughOutwardFour D hD root) {v : V} (hv : v ∈ S.walk.support) :
    S.first ∈ (treePath D hD root v).support :=
  rough_band_start_ancestor D hD S.walk (S.length_eq ▸ S.rooted) hv

theorem first_depth_le (S : RoughOutwardFour D hD root) {v : V} (hv : v ∈ S.walk.support) :
    D.dist root S.first ≤ D.dist root v := by
  have ha := S.first_ancestor hv
  let p := treePath D hD root v
  have hd := D.dist_le (p.takeUntil S.first ha)
  exact hd.trans (by simpa only [p, treePath_length] using p.length_takeUntil_le_length ha)

def child (S : RoughOutwardFour D hD root) (i : Fin 4) : V := S.walk.getVert (i.val + 1)

theorem walk_eq (S : RoughOutwardFour D hD root) :
    S.walk = treePath D hD S.first S.last := by
  apply eq_treePath_of_isPath D hD
  apply S.walk.isPath_of_length_eq_dist
  have hh := hD.connected.dist_triangle (u := root) (v := S.first) (w := S.last)
  have hl := D.dist_le S.walk
  rw [S.length_eq] at hl ⊢

  rw [S.rooted] at hh
  omega

theorem child_mem (S : RoughOutwardFour D hD root) (i : Fin 4) :
    S.child i ∈ S.walk.support := by
  exact S.walk.getVert_mem_support _

/-- The selected ordinary edges are indexed by their entering child
vertices. Adjacent cut edges cannot both be hard under a matching. -/
theorem ordinary_pins (S : RoughOutwardFour D hD root) (H : SimpleGraph V)
    (hm : ∀ {v x y : V}, H.Adj v x → H.Adj v y → x = y) :
    ∃ i j : Fin 4, ¬ H.Adj (S.walk.getVert i) (S.child i) ∧
      ¬ H.Adj (S.walk.getVert j) (S.child j) ∧
      i.val < j.val ∧ j.val ≤ i.val + 2 ∧ S.child i ≠ S.child j := by
  let hard (i : Fin 4) := H.Adj (S.walk.getVert i) (S.child i)
  have hp : S.walk.IsPath := by rw [S.walk_eq]; exact treePath_isPath D hD _ _
  have hn (i j : Fin 4) (h : j.val = i.val + 1) (hi : hard i) (hj : hard j) : False := by
    change H.Adj (S.walk.getVert i.val) (S.walk.getVert (i.val + 1)) at hi
    change H.Adj (S.walk.getVert j.val) (S.walk.getVert (j.val + 1)) at hj
    rw [h] at hj
    have he := hm hi.symm hj
    have heq := hp.getVert_injOn (show i.val ∈ Iic S.walk.length from by
      simp [S.length_eq] <;> omega) (show i.val + 1 + 1 ∈ Iic S.walk.length from by
        simp [S.length_eq] <;> omega) he
    omega
  obtain ⟨i,j,hi,hj,hij,hd⟩ := roughFour_choose_ordinary hard hn
  refine ⟨i,j,hi,hj,hij,hd,?_⟩
  intro hc
  have he := hp.getVert_injOn (show i.val + 1 ∈ Iic S.walk.length from by
    simp [S.length_eq] <;> omega) (show j.val + 1 ∈ Iic S.walk.length from by
      simp [S.length_eq] <;> omega) hc
  omega

end RoughOutwardFour

/-- A simple walk whose entrance has minimum root depth attaches to
the root path there, so it points outward for its entire length. -/
theorem rough_rooted_of_min_depth (D : SimpleGraph V) (hD : D.IsTree) [DecidableRel D.Adj]
    (root : V) {x y : V} (q : D.Walk x y) (hxs : ∀ z ∈ q.support, D.dist root x ≤ D.dist root z)
    (hlq : q.length = D.dist x y) : D.dist root y = D.dist root x + q.length := by
  let r := treePath D hD root x
  have hd : r.support.dropLast.Disjoint q.support := by
    apply List.disjoint_left.mpr
    intro w hw hwq
    have hw' : w ∈ r.support := List.mem_of_mem_dropLast hw
    have hne : w ≠ x := fun h => by
      subst w
      have hn : r.support.Nodup := (treePath_isPath D hD root x).support_nodup
      have he : r.support.dropLast ++ [x] = r.support := by
        simpa only [Walk.getLast_support] using List.dropLast_append_getLast r.support_ne_nil
      rw [← he] at hn
      exact (List.disjoint_left.mp (List.Nodup.disjoint hn)) hw (by simp)
    have hlt := r.length_takeUntil_lt_length hw' hne
    have he := eq_treePath_of_isPath D hD ((treePath_isPath D hD root x).takeUntil hw')
    rw [he, treePath_length, treePath_length] at hlt
    exact (not_lt_of_ge (hxs w hwq)) hlt
  have hrq : (r.append q).IsPath := (Walk.isPath_append' r q).mpr
    ⟨(treePath_isPath D hD root x).dropLast, q.isPath_of_length_eq_dist hlq, hd⟩
  have he := congrArg Walk.length (eq_treePath_of_isPath D hD hrq)
  rw [Walk.length_append, treePath_length, treePath_length] at he
  exact he.symm

/-- If the root is outside a degree-two band, it enters its geodesic
at one of the two boundary vertices. -/
theorem rough_band_orient (D : SimpleGraph V) (hD : D.IsTree) [DecidableRel D.Adj]
    (root : V) {a b : V} (p : D.Walk a b)
    (hlen : p.length = D.dist a b) (hroot : root ∉ p.support)
    (hdegree : ∀ v ∈ p.support, v ≠ a → v ≠ b → D.degree v = 2) :
    D.dist root b = D.dist root a + p.length ∨ D.dist root a = D.dist root b + p.length := by
  let S := p.support.toFinset
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S (D.dist root)
    ⟨a,List.mem_toFinset.mpr p.start_mem_support⟩
  have hv' : v ∈ p.support := List.mem_toFinset.mp hv
  have hpos : 0 < D.dist root v := hD.connected.pos_dist_of_ne (fun h => hroot (h.symm ▸ hv'))
  let par := treeParent D hD root v hpos
  have hp := treeParent_spec D hD root v hpos
  change D.Adj v par ∧ D.dist root par + 1 = D.dist root v at hp

  have hpout : par ∉ S := fun h => by
    have := hmin par h
    omega
  have hvEnd : v = a ∨ v = b := by
    by_contra! hn
    obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hv'
    have hj0 : 0 < j := by
      by_contra! hh
      have : j = 0 := by omega
      exact hn.1 (by simpa [this] using hj.symm)
    have hjL : j < p.length := by
      by_contra! hh
      have : j = p.length := by omega
      exact hn.2 (by simpa [this] using hj.symm)
    let x := p.getVert (j - 1)
    let y := p.getVert (j + 1)
    have hxs : x ∈ S := List.mem_toFinset.mpr (p.getVert_mem_support _)
    have hys : y ∈ S := List.mem_toFinset.mpr (p.getVert_mem_support _)
    have hxy : x ≠ y := by
      intro he
      have hh := (p.isPath_of_length_eq_dist hlen).getVert_injOn
        (show j - 1 ∈ Iic p.length from by simp; omega)
        (show j + 1 ∈ Iic p.length from by simp; omega) he
      omega
    have hpa := hp.1
    have hxa : D.Adj v x := by
      have h := p.adj_getVert_succ (i := j - 1) (by omega)
      simpa [x, Nat.sub_add_cancel hj0, hj] using h.symm
    have hya : D.Adj v y := by simpa [y, hj] using p.adj_getVert_succ hjL
    have hn₁ : par ≠ x := fun h => hpout (h.symm ▸ hxs)
    have hn₂ : par ≠ y := fun h => hpout (h.symm ▸ hys)
    have hsub : ({par,x,y} : Finset V) ⊆ D.neighborFinset v := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simpa only [mem_neighborFinset] using ‹D.Adj v _›
    have hcard := Finset.card_le_card hsub
    rw [D.card_neighborFinset_eq_degree, hdegree v hv' hn.1 hn.2] at hcard
    simp [hn₁, hn₂, hxy] at hcard
  rcases hvEnd with hh | hh
  · left
    exact rough_rooted_of_min_depth D hD root p (by intro q hq; exact hh ▸ hmin q (List.mem_toFinset.mpr hq)) hlen
  · right
    have hrev : p.reverse.length = D.dist b a := by rw [Walk.length_reverse, hlen, SimpleGraph.dist_comm]
    rw [← p.length_reverse]
    apply rough_rooted_of_min_depth D hD root p.reverse (hlq := hrev)
    intro q hq
    rw [Walk.support_reverse, List.mem_reverse] at hq
    exact hh ▸ hmin q (List.mem_toFinset.mpr hq)

/-- In a deepest-first schedule, no child coordinate of the current
cut occurs on the root-to-band path of a later cut. -/
theorem rough_long_deepest_order {ι : Type*} [DecidableEq ι]
    (D : SimpleGraph V) (hD : D.IsTree) (root : V)
    (S : ι → RoughOutwardFour D hD root) (chosen : Finset ι)
    (hdis : ∀ i ∈ chosen, ∀ j ∈ chosen, i ≠ j →
      Disjoint (S i).walk.support.toFinset (S j).walk.support.toFinset) :
    ∃ L : List ι, L.Nodup ∧ L.toFinset = chosen ∧
      L.Pairwise (fun i j => ∀ a ∈ (S i).walk.support, ∀ b ∈ (S j).walk.support,
        a ∉ (treePath D hD root b).support) := by
  let depth (i : ι) := D.dist root (S i).first
  obtain ⟨L, hn, hL, hp⟩ := rough_decreasing_order depth chosen
  refine ⟨L, hn, hL, ?_⟩
  have hpair : L.Pairwise fun i j => i ≠ j ∧ depth j ≤ depth i :=
    (List.nodup_iff_pairwise_ne.mp hn).and hp
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have ⟨hne, hdepth⟩ := List.pairwise_iff_getElem.mp hpair i j hi hj hij
  let x := L[i]
  let y := L[j]
  have hx : x ∈ chosen := hL ▸ List.mem_toFinset.mpr (List.getElem_mem hi)
  have hy : y ∈ chosen := hL ▸ List.mem_toFinset.mpr (List.getElem_mem hj)
  intro a ha b hb hab
  have hconv : ∀ v ∈ (S y).walk.support.toFinset, ∀ w ∈ (S y).walk.support.toFinset,
      ∀ z ∈ (treePath D hD v w).support, z ∈ (S y).walk.support.toFinset := by
    rw [(S y).walk_eq]
    exact fun v hv w hw z hz => List.mem_toFinset.mpr
      (rough_treePath_convex D hD (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hw) hz)
  have hlt := rough_disjoint_path_dependency D hD root hconv
    (hdis x hx y hy hne) (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
    (List.mem_toFinset.mpr (S y).walk.start_mem_support) hab
  exact (not_lt_of_ge (hdepth.trans ((S x).first_depth_le ha))) hlt

end CoulombR3.Section2

import CoulombR3.Section2.RoughBandSeparation

/-! Instantiate the long-cut schedule from disjoint packed degree-two
bands of the spanned tree. -/

open Set SimpleGraph
open scoped Sym2

namespace CoulombR3.Section2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The long alternative of packing gives disjoint groups of actual
oriented four-edge cuts. Their ordered list contains every band segment. -/
theorem rough_packed_band_cuts_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (centre : ι → V) (level : ι → ℕ)
    (hpositive : ∀ i, 0 < level i) (hlevel : ∀ i, level i + 4 ≤ 32)
    (hsep : ∀ i j, i ≠ j → 64 < U.dist (centre i) (centre j))
    (hroot : ∀ i, 32 < U.dist (centre i) root)
    (hlo : ∀ i, 1 ≤ (treeLevel U (centre i) (level i)).card)
    (hhi : ∀ i, (treeLevel U (centre i) (level i)).card ≤ 5)
    (hdegree : ∀ i v, level i ≤ U.dist (centre i) v →
      U.dist (centre i) v ≤ level i + 4 → U.degree v = 2)
    (hband : ∀ i v, U.dist (centre i) v = level i →
      ∃ u, U.dist (centre i) u = level i + 4 ∧ ∃ p : U.Walk v u, p.length = 4) :
    let I := Σ i, treeLevel U (centre i) (level i)
    ∃ S : I → RoughOutwardFour U hU root,
      (∀ (i : I) v, v ∈ (S i).walk.support →
        level i.1 ≤ U.dist (centre i.1) v ∧ U.dist (centre i.1) v ≤ level i.1 + 4) ∧
      (∀ i j, i ≠ j → Disjoint (S i).walk.support.toFinset (S j).walk.support.toFinset) ∧
      (∀ (G : SimpleGraph V), G ≤ U →
        ∀ i, (∀ j : treeLevel U (centre i) (level i),
          ∃ e ∈ (S ⟨i,j⟩).walk.edges, e ∉ G.edgeSet) →
        ∀ v, level i + 4 ≤ U.dist (centre i) v → ¬ G.Reachable (centre i) v) ∧
      ∃ L : List I, L.Nodup ∧ L.toFinset = Finset.univ ∧
        L.Pairwise (fun i j => ∀ a ∈ (S i).walk.support, ∀ b ∈ (S j).walk.support,
          a ∉ (treePath U hU root b).support) := by
  classical
  let J (i : ι) := treeLevel U (centre i) (level i)
  let I := Σ i, J i
  have hstart (i : I) : U.dist (centre i.1) i.2 = level i.1 :=
    (Finset.mem_filter.mp i.2.property).2
  have hex (i : I) := hband i.1 i.2 (hstart i)
  choose last hlast p hlen using hex
  have hgeo (i : I) : (p i).length = U.dist i.2 (last i) := by
    have h₁ := U.dist_le (p i)
    have h₂ := hU.connected.dist_triangle (u := centre i.1) (v := i.2.val) (w := last i)
    rw [hlast i, hstart i] at h₂
    rw [hlen i] at h₁ ⊢
    omega
  have hs (i : I) (v : V) (hv : v ∈ (p i).support) :
      level i.1 ≤ U.dist (centre i.1) v ∧ U.dist (centre i.1) v ≤ level i.1 + 4 := by
    have hh := U.dist_le ((treePath U hU (centre i.1) i.2).append ((p i).takeUntil v hv))
    have hl := U.dist_le ((treePath U hU (centre i.1) v).append ((p i).dropUntil v hv))
    rw [Walk.length_append, treePath_length, hstart i] at hh
    rw [Walk.length_append, treePath_length, hlast i] at hl
    have h₁ := (p i).length_takeUntil_le_length hv
    have h₂ := (p i).length_dropUntil_le_length hv
    rw [hlen i] at h₁ h₂
    omega
  have ho (i : I) : U.dist root (last i) = U.dist root i.2 + (p i).length ∨
      U.dist root i.2 = U.dist root (last i) + (p i).length := by
    refine rough_band_orient U hU root (p i) (hgeo i) (fun hh => ?_)
      (fun v hv _ _ => hdegree i.1 v (hs i v hv).1 (hs i v hv).2)
    exact (not_lt_of_ge ((hs i root hh).2.trans (hlevel i.1))) (hroot i.1)
  have build (i : I) : ∃ s : RoughOutwardFour U hU root, s.walk.support.toFinset = (p i).support.toFinset ∧
      ∀ e, e ∈ s.walk.edges ↔ e ∈ (p i).edges := by
    rcases ho i with hh | hh
    · exact ⟨⟨i.2, last i, p i, hlen i, hlen i ▸ hh⟩, rfl, fun _ => Iff.rfl⟩
    · refine ⟨⟨last i, i.2, (p i).reverse, by rw [Walk.length_reverse, hlen i], hlen i ▸ hh⟩, ?_, ?_⟩
      · simp [Walk.support_reverse]
      · intro e
        change e ∈ (p i).reverse.edges ↔ e ∈ (p i).edges
        rw [Walk.edges_reverse, List.mem_reverse]
  choose S hS hedge using build
  have hsupport (i : I) (v : V) (hv : v ∈ (S i).walk.support) : v ∈ (p i).support :=
    List.mem_toFinset.mp (hS i ▸ List.mem_toFinset.mpr hv)
  have hd (i j : I) (hij : i ≠ j) : Disjoint (S i).walk.support.toFinset (S j).walk.support.toFinset := by
    rw [hS, hS]
    by_cases he : i.1 = j.1
    · obtain ⟨i, v⟩ := i
      obtain ⟨j, w⟩ := j
      dsimp only at he
      subst j
      let iv : I := ⟨i,v⟩
      let iw : I := ⟨i,w⟩
      exact rough_band_walk_disjoint U hU (centre := centre i) (p iv) (p iw)
        (((hlast iv).trans (congrArg (· + 4) (hstart iv).symm)).trans
          (congrArg (U.dist (centre i) v.val + ·) (hlen iv).symm))
        (((hlast iw).trans (congrArg (· + 4) (hstart iw).symm)).trans
          (congrArg (U.dist (centre i) w.val + ·) (hlen iw).symm))
        ((hstart iv).trans (hstart iw).symm) (fun h => hij (congrArg (Sigma.mk i) (Subtype.ext h)))
    · apply Finset.disjoint_left.mpr
      intro v hv hw
      have h := hU.connected.dist_triangle (u := centre i.1) (v := v) (w := centre j.1)
      rw [U.dist_comm (u := v)] at h
      have hv' := (hs i v (List.mem_toFinset.mp hv)).2.trans (hlevel i.1)
      have hw' := (hs j v (List.mem_toFinset.mp hw)).2.trans (hlevel j.1)
      exact (not_lt_of_ge (h.trans (by omega))) (hsep i.1 j.1 he)
  refine ⟨S, fun i v hv => hs i v (hsupport i v hv), hd, ?_,
    rough_long_deepest_order U hU root S Finset.univ (fun i _ j _ h => hd i j h)⟩
  intro G hG i hmissing v hv
  apply rough_cut_band_separates U hU G hG (centre i) v (hpositive i) hv (hdegree i)
  intro a ha
  let j : I := ⟨i, ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩⟩
  obtain ⟨e, he, hno⟩ := hmissing j.2
  have he' := (hedge j e).mp he
  obtain ⟨q,hq,heq⟩ := List.mem_iff_getElem.mp he'
  have hq' : q < 4 := by rwa [Walk.length_edges, hlen j] at hq
  refine ⟨last j, hlast j, p j, hlen j, ⟨q,hq'⟩, ?_⟩
  rw [Walk.getElem_edges] at heq
  exact fun hh => hno (heq ▸ G.mem_edgeSet.mpr hh)

/-- The long alternative of packing gives disjoint groups of actual
oriented four-edge cuts. Their ordered list contains every band segment. -/
theorem rough_packed_band_cuts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (centre : ι → V) (level : ι → ℕ)
    (hpositive : ∀ i, 0 < level i) (hlevel : ∀ i, level i + 4 ≤ 32)
    (hsep : ∀ i j, i ≠ j → 64 < U.dist (centre i) (centre j))
    (hroot : ∀ i, 32 < U.dist (centre i) root)
    (hlo : ∀ i, 1 ≤ (treeLevel U (centre i) (level i)).card)
    (hhi : ∀ i, (treeLevel U (centre i) (level i)).card ≤ 5)
    (hdegree : ∀ i v, level i ≤ U.dist (centre i) v →
      U.dist (centre i) v ≤ level i + 4 → U.degree v = 2)
    (hband : ∀ i v, U.dist (centre i) v = level i →
      ∃ u, U.dist (centre i) u = level i + 4 ∧ ∃ p : U.Walk v u, p.length = 4) :
    let I := Σ i, treeLevel U (centre i) (level i)
    ∃ S : I → RoughOutwardFour U hU root,
      (∀ (i : I) v, v ∈ (S i).walk.support →
        level i.1 ≤ U.dist (centre i.1) v ∧ U.dist (centre i.1) v ≤ level i.1 + 4) ∧
      (∀ i j, i ≠ j → Disjoint (S i).walk.support.toFinset (S j).walk.support.toFinset) ∧
      (∀ (G : SimpleGraph V), G ≤ U →
        (∀ i, ∃ e ∈ (S i).walk.edges, e ∉ G.edgeSet) →
        ∀ i v, level i + 4 ≤ U.dist (centre i) v → ¬ G.Reachable (centre i) v) ∧
      ∃ L : List I, L.Nodup ∧ L.toFinset = Finset.univ ∧
        L.Pairwise (fun i j => ∀ a ∈ (S i).walk.support, ∀ b ∈ (S j).walk.support,
          a ∉ (treePath U hU root b).support) := by
  obtain ⟨S,hs,hd,hsep',L,hn,hu,ho⟩ := rough_packed_band_cuts_local U hU root centre level
    hpositive hlevel hsep hroot hlo hhi hdegree hband
  exact ⟨S,hs,hd,fun G hG hmissing i => hsep' G hG i (fun j => hmissing ⟨i,j⟩),L,hn,hu,ho⟩

/-- Apply the schedule construction to the long branch returned by
the packing theorem, with distances compared in the actual spanned
subtree. -/
theorem rough_pack_long_schedule
    (D : SimpleGraph V) (hD : D.IsTree) (root : V)
    (I : Finset V) (w : V → V) {n : ℕ}
    (hsep : (I : Set V).Pairwise fun z₁ z₂ => 64 < D.dist z₁ z₂)
    (hroot : ∀ z ∈ I, 32 < D.dist z root)
    (hopp : ∀ z ∈ I, ∀ z' ∈ I, 32 < D.dist (w z) z')
    (hpack :
      let S := insert root (I ∪ I.image w)
      let U := spanTree D hD root S
      letI := Classical.decRel U.Adj
      ∃ I' ⊆ I, n ≤ I'.card ∧ ∀ z ∈ I',
        ∃ hz : z ∈ spanVerts D hD root S,
        ∃ b ∈ packBands,
          1 ≤ (treeLevel U ⟨z, hz⟩ b).card ∧
          (treeLevel U ⟨z, hz⟩ b).card ≤ 5 ∧
          (∀ v, b ≤ U.dist ⟨z, hz⟩ v → U.dist ⟨z, hz⟩ v ≤ b + 4 → U.degree v = 2) ∧
          (∀ v, U.dist ⟨z, hz⟩ v = b →
            ∃ u, U.dist ⟨z, hz⟩ u = b + 4 ∧ ∃ p : U.Walk v u, p.length = 4)) :
    let S := insert root (I ∪ I.image w)
    let U := spanTree D hD root S
    let hr := Finset.mem_insert_self root (I ∪ I.image w)
    let r : spanVerts D hD root S := ⟨root, subset_spanVerts D hD root S hr⟩
    let hU := spanTree_isTree D hD root S hr
    ∃ (J : Finset V) (_ : J ⊆ I) (_ : J.card = n)
      (centre : J → spanVerts D hD root S) (_ : ∀ i, (centre i).val = i.val)
      (level : J → ℕ) (_ : ∀ i, level i ∈ packBands),
      let K := Σ i, treeLevel U (centre i) (level i)
      ∃ (opp : J → spanVerts D hD root S) (_ : ∀ i, (opp i).val = w i.val)
        (cut : K → RoughOutwardFour U hU r),
      (∀ (G : SimpleGraph (spanVerts D hD root S)), G ≤ U →
        (∀ i, ∃ e ∈ (cut i).walk.edges, e ∉ G.edgeSet) →
        (∀ i, ¬ G.Reachable (centre i) r) ∧
        (∀ i j, i ≠ j → ¬ G.Reachable (centre i) (centre j)) ∧
        (∀ i j, ¬ G.Reachable (centre i) (opp j))) ∧
      ∃ L : List K, L.Nodup ∧ L.toFinset = Finset.univ ∧
        L.Pairwise (fun i j => ∀ a ∈ (cut i).walk.support, ∀ b ∈ (cut j).walk.support,
          a ∉ (treePath U hU r b).support) := by
  classical
  let S := insert root (I ∪ I.image w)
  let U := spanTree D hD root S
  have hr : root ∈ S := Finset.mem_insert_self ..
  let r : spanVerts D hD root S := ⟨root, subset_spanVerts D hD root S hr⟩
  let hU := spanTree_isTree D hD root S hr
  obtain ⟨I', hI', hn, hB⟩ := hpack
  obtain ⟨J, hJ, hc⟩ := Finset.exists_subset_card_eq hn
  have hJI := hJ.trans hI'
  have hdata (j : J) := hB j (hJ j.property)
  choose mem level hm hlo hhi hdeg hband using hdata
  let centre (j : J) : spanVerts D hD root S := ⟨j,mem j⟩
  have hd (i j : J) (h : i ≠ j) : 64 < U.dist (centre i) (centre j) := by
    rw [spanTree_dist]
    exact hsep (hJI i.property) (hJI j.property) (fun hh => h (Subtype.ext hh))
  have hr' (i : J) : 32 < U.dist (centre i) r := by
    rw [spanTree_dist]
    exact hroot i (hJI i.property)
  have hlevel (i : J) : level i + 4 ≤ 32 := by
    have h := hm i
    simp only [packBands, Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hpos (i : J) : 0 < level i := by
    have h := hm i
    simp only [packBands, Finset.mem_insert, Finset.mem_singleton] at h
    omega
  obtain ⟨cut, _, _, hseparate, L, hnodup, hlist, horder⟩ := rough_packed_band_cuts U hU r centre level
    hpos hlevel hd hr' hlo hhi hdeg hband
  let opp (j : J) : spanVerts D hD root S := ⟨w j,
    subset_spanVerts D hD root S (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem w (hJI j.property))))⟩
  refine ⟨J, hJI, hc, centre, fun _ => rfl, level, hm, opp, fun _ => rfl, cut, ?_,
    L, hnodup, hlist, horder⟩
  intro G hG hcut
  refine ⟨fun i => hseparate G hG hcut i r ((hlevel i).trans (hr' i).le),
    fun i j hij => hseparate G hG hcut i (centre j) (by linarith [hlevel i, hd i j hij]),
    fun i j => hseparate G hG hcut i (opp j) ?_⟩
  have hh := hopp j (hJI j.property) i (hJI i.property)
  rw [D.dist_comm (u := w j)] at hh
  rw [spanTree_dist]
  exact (hlevel i).trans hh.le

end CoulombR3.Section2

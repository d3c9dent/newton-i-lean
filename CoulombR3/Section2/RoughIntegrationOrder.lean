import CoulombR3.Section2.PackLemma
import CoulombR3.Section2.RoughTreeVolume

/-! Root-depth order for the pin sets delivered by the packing lemma. -/

open Set SimpleGraph
open scoped Sym2

namespace CoulombR3.Section2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All vertices on the unique path between vertices of a tree path
belong to that path. -/
theorem rough_treePath_convex (D : SimpleGraph V) (hD : D.IsTree) {r s x y : V}
    (hx : x ∈ (treePath D hD r s).support) (hy : y ∈ (treePath D hD r s).support) :
    (treePath D hD x y).support ⊆ (treePath D hD r s).support := by
  let p := treePath D hD r s
  have hy' : y ∈ (p.takeUntil x hx).support ∨ y ∈ (p.dropUntil x hx).support := by
    have he := p.take_spec hx
    have hh : y ∈ ((p.takeUntil x hx).append (p.dropUntil x hx)).support := he.symm ▸ hy
    rwa [Walk.mem_support_append_iff] at hh
  rcases hy' with h | h
  · let q := (p.takeUntil x hx).dropUntil y h
    intro z hz
    have hq := treePath_support_subset_of_walk D hD q.reverse z hz
    rw [Walk.support_reverse, List.mem_reverse] at hq
    exact p.support_takeUntil_subset_support hx ((p.takeUntil x hx).support_dropUntil_subset_support h hq)
  · let q := (p.dropUntil x hx).takeUntil y h
    intro z hz
    have hq := treePath_support_subset_of_walk D hD q z hz
    exact p.support_dropUntil_subset_support hx ((p.dropUntil x hx).support_takeUntil_subset_support h hq)

/-- An ancestor from one disjoint path that affects a vertex of a second
path lies strictly above every vertex on that second path. -/
theorem rough_disjoint_path_dependency (D : SimpleGraph V) (hD : D.IsTree) (root : V)
    {S U : Finset V}
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ (treePath D hD x y).support, z ∈ U)
    (hdis : Disjoint S U) {a v w : V} (ha : a ∈ S) (hv : v ∈ U) (hw : w ∈ U)
    (hanc : a ∈ (treePath D hD root v).support) :
    D.dist root a < D.dist root w := by
  have hap : a ∈ (treePath D hD root w).support :=
    (treePath_support_subset_union D hD w root v a hanc).elim
      (fun h => by rwa [← treePath_reverse D hD root w, Walk.support_reverse, List.mem_reverse] at h)
      (fun h => False.elim (Finset.disjoint_left.mp hdis ha (hU w hw v hv a h)))
  have hne : a ≠ w := by intro h; exact Finset.disjoint_left.mp hdis ha (h.symm ▸ hw)
  have hlen := (treePath D hD root w).length_takeUntil_lt_length hap hne
  have he := eq_treePath_of_isPath D hD ((treePath_isPath D hD root w).takeUntil hap)
  rwa [he, treePath_length, treePath_length] at hlen

private theorem rough_cycle_convex (D : SimpleGraph V) (hD : D.IsTree) (e : Sym2 V) :
    ∀ x ∈ chordCycleVerts D hD e, ∀ y ∈ chordCycleVerts D hD e,
      ∀ z ∈ (treePath D hD x y).support, z ∈ chordCycleVerts D hD e := by
  induction e using Sym2.ind with
  | _ r s =>
    simp only [chordCycleVerts, Sym2.lift_mk, List.mem_toFinset]
    exact fun x hx y hy z hz => rough_treePath_convex D hD hx hy hz

private theorem rough_cycle_nonempty (D : SimpleGraph V) (hD : D.IsTree) (e : Sym2 V) :
    (chordCycleVerts D hD e).Nonempty := by
  induction e using Sym2.ind with
  | _ r s =>
    exact ⟨r, by simpa only [chordCycleVerts, Sym2.lift_mk, List.mem_toFinset] using
      (treePath D hD r s).start_mem_support⟩

/-- Lowest root depth of a chord path, computed on its actual vertex set. -/
noncomputable def roughCycleDepth (D : SimpleGraph V) (hD : D.IsTree) (root : V) (e : Sym2 V) : ℕ :=
  ((chordCycleVerts D hD e).image (D.dist root)).min'
    ((rough_cycle_nonempty D hD e).image _)

theorem rough_decreasing_order {α : Type*} [DecidableEq α] (depth : α → ℕ) (F : Finset α) :
    ∃ L : List α, L.Nodup ∧ L.toFinset = F ∧ L.Pairwise (fun i j => depth j ≤ depth i) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases he : F.Nonempty
    · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image F depth he
      obtain ⟨L, hn, hL, hp⟩ := ih (F.erase x) (Finset.erase_ssubset hx)
      have hnot : x ∉ L := by rw [← List.mem_toFinset, hL]; simp
      refine ⟨x :: L, List.nodup_cons.mpr ⟨hnot, hn⟩, ?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
      · rw [List.toFinset_cons, hL, Finset.insert_erase hx]
      · intro y hy
        have hy' : y ∈ F.erase x := hL ▸ List.mem_toFinset.mpr hy
        exact hmax y (Finset.mem_of_mem_erase hy')
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      exact ⟨[], by simp⟩

/-- For the disjoint short cycles furnished by `l:pack`, remove the
paths from deepest to shallowest. No removed path pin can influence
any later path through an ancestor, even if it forces its parent. -/
theorem rough_packed_short_order (D : SimpleGraph V) (hD : D.IsTree) (root : V)
    (F : Finset (Sym2 V))
    (hdis : (F : Set (Sym2 V)).Pairwise fun e f =>
      Disjoint (chordCycleVerts D hD e) (chordCycleVerts D hD f)) :
    ∃ L : List (Sym2 V), L.Nodup ∧ L.toFinset = F ∧
      L.Pairwise fun e f => ∀ a ∈ chordCycleVerts D hD e, ∀ v ∈ chordCycleVerts D hD f,
        a ∉ (treePath D hD root v).support := by
  obtain ⟨L, hn, hL, hp⟩ := rough_decreasing_order (roughCycleDepth D hD root) F
  refine ⟨L, hn, hL, ?_⟩
  have hp' := hp.and hn
  refine hp'.imp_of_mem (fun {e f} he hf ⟨hle, hne⟩ a ha v hv hanc => ?_)
  have hF (x : Sym2 V) (hx : x ∈ L) : x ∈ F := hL ▸ List.mem_toFinset.mpr hx
  have hd := hdis (hF e he) (hF f hf) hne
  have hmin_e : roughCycleDepth D hD root e ≤ D.dist root a :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)
  have hmin_f : roughCycleDepth D hD root f ∈ (chordCycleVerts D hD f).image (D.dist root) :=
    Finset.min'_mem _ _
  obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hmin_f
  have hlt := rough_disjoint_path_dependency D hD root (rough_cycle_convex D hD f) hd ha hv hw hanc
  rw [hw_eq] at hlt
  omega

/-- Select a deepest-first ordered short family directly from the
short-cycle outcome of the packing lemma, retaining the long outcome
as the alternative. -/
theorem rough_short_order_of_pack (D : SimpleGraph V) (hD : D.IsTree) (root : V)
    (P : SimpleGraph V) {n M0 : ℕ} (hn : 1 ≤ n)
    (hfan : FanPathBound P M0) (chords : Finset (Sym2 V))
    (hchords : ∀ e ∈ chords, IsPresentChord D hD P e) (hK : packK n M0 ≤ chords.card) :
    (∃ L : List (Sym2 V), L.Nodup ∧ L.length = n ∧
      (∀ e ∈ L, e ∈ chords ∧ chordCycleLen D e ≤ 300) ∧
      L.Pairwise fun e f => ∀ a ∈ chordCycleVerts D hD e, ∀ v ∈ chordCycleVerts D hD f,
        a ∉ (treePath D hD root v).support) ∨
    (∃ (I : Finset V) (w : V → V),
      2 * n ≤ I.card ∧ (∀ z ∈ I, s(z, w z) ∈ chords) ∧
      ((I : Set V).Pairwise fun z₁ z₂ => 64 < D.dist z₁ z₂) ∧
      (∀ z ∈ I, 32 < D.dist z root) ∧ (∀ z ∈ I, ∀ z' ∈ I, 32 < D.dist (w z) z') ∧
      (let S := insert root (I ∪ I.image w)
       let U := spanTree D hD root S
       letI := Classical.decRel U.Adj
       ∃ I' ⊆ I, n ≤ I'.card ∧ ∀ z ∈ I',
         ∃ hz : z ∈ spanVerts D hD root S,
         ∃ b ∈ packBands,
           1 ≤ (treeLevel U ⟨z, hz⟩ b).card ∧
           (treeLevel U ⟨z, hz⟩ b).card ≤ 5 ∧
           (∀ v, b ≤ U.dist ⟨z, hz⟩ v → U.dist ⟨z, hz⟩ v ≤ b + 4 → U.degree v = 2) ∧
           (∀ v, U.dist ⟨z, hz⟩ v = b →
             ∃ u, U.dist ⟨z, hz⟩ u = b + 4 ∧ ∃ p : U.Walk v u, p.length = 4))) := by
  rcases lemma_2_5_pack D hD root P hn hfan chords hchords hK with
    ⟨F, hsub, hcard, hshort, hdis⟩ | hlong
  · obtain ⟨L, hn', hL, hp⟩ := rough_packed_short_order D hD root F hdis
    refine Or.inl ⟨L, hn', ?_, ?_, hp⟩
    · rw [← List.toFinset_card_of_nodup hn', hL, hcard]
    · intro e he
      have hf : e ∈ F := hL ▸ List.mem_toFinset.mpr he
      exact ⟨hsub hf, hshort e hf⟩
  · exact Or.inr hlong

/-- Root depth distinguishes vertices on any one simple root path. -/
theorem rough_root_depth_injective (D : SimpleGraph V) (hD : D.IsTree) (root w : V) :
    Set.InjOn (D.dist root) {v | v ∈ (treePath D hD root w).support} := by
  intro x hx y hy heq
  let p := treePath D hD root w
  have h1 := eq_treePath_of_isPath D hD ((treePath_isPath D hD root w).takeUntil hx)
  have h2 := eq_treePath_of_isPath D hD ((treePath_isPath D hD root w).takeUntil hy)
  have hlen : (p.takeUntil x hx).length = (p.takeUntil y hy).length := by
    dsimp [p]
    rw [h1, h2, treePath_length, treePath_length, heq]
  exact (p.getVert_length_takeUntil hx).symm.trans
    ((congrArg p.getVert hlen).trans (p.getVert_length_takeUntil hy))

/-- An outward band walk is part of a single root-to-vertex path,
rooted at the band centre. Every vertex on the walk descends from
its starting vertex. -/
theorem rough_band_start_ancestor (D : SimpleGraph V) (hD : D.IsTree)
    {centre a b : V} (p : D.Walk a b)
    (hlevel : D.dist centre b = D.dist centre a + p.length)
    {x : V} (hx : x ∈ p.support) :
    a ∈ (treePath D hD centre x).support := by
  let q := p.takeUntil x hx
  let r := p.dropUntil x hx
  have hsum : q.length + r.length = p.length := by
    rw [← Walk.length_append, p.take_spec hx]
  have hUpper := D.dist_le ((treePath D hD centre a).append q)
  rw [Walk.length_append, treePath_length] at hUpper
  have hLower := D.dist_le ((treePath D hD centre x).append r)
  rw [Walk.length_append, treePath_length, hlevel] at hLower
  have heq : ((treePath D hD centre a).append q).length = D.dist centre x := by
    rw [Walk.length_append, treePath_length]
    omega
  have he := eq_treePath_of_isPath D hD (Walk.isPath_of_length_eq_dist _ heq)
  rw [← he, Walk.mem_support_append_iff]
  exact Or.inl (treePath D hD centre a).end_mem_support

/-- The walks from different inner-boundary vertices of a packed band
are disjoint. Both endpoints of each walk are in the stated levels. -/
theorem rough_band_walk_disjoint (D : SimpleGraph V) (hD : D.IsTree)
    {centre a₁ a₂ b₁ b₂ : V} (p₁ : D.Walk a₁ b₁) (p₂ : D.Walk a₂ b₂)
    (h₁ : D.dist centre b₁ = D.dist centre a₁ + p₁.length)
    (h₂ : D.dist centre b₂ = D.dist centre a₂ + p₂.length)
    (hdepth : D.dist centre a₁ = D.dist centre a₂) (hne : a₁ ≠ a₂) :
    Disjoint p₁.support.toFinset p₂.support.toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx₁ hx₂
  have ha₁ := rough_band_start_ancestor D hD p₁ h₁ (List.mem_toFinset.mp hx₁)
  have ha₂ := rough_band_start_ancestor D hD p₂ h₂ (List.mem_toFinset.mp hx₂)
  exact hne (rough_root_depth_injective D hD centre x ha₁ ha₂ hdepth)

/-- Extract the separate four-edge segments from one long-cycle packed
band. The bound of five uses the size of its inner boundary. -/
theorem rough_long_band_paths (D : SimpleGraph V) (hD : D.IsTree) (centre : V)
    {level : ℕ}
    (hlo : 1 ≤ (treeLevel D centre level).card)
    (hhi : (treeLevel D centre level).card ≤ 5)
    (hband : ∀ v, D.dist centre v = level →
      ∃ u, D.dist centre u = level + 4 ∧ ∃ p : D.Walk v u, p.length = 4) :
    ∃ (last : treeLevel D centre level → V)
      (segment : ∀ a : treeLevel D centre level, D.Walk a (last a)),
      1 ≤ Fintype.card (treeLevel D centre level) ∧
      Fintype.card (treeLevel D centre level) ≤ 5 ∧
      (∀ a, D.dist centre (last a) = level + 4 ∧ (segment a).length = 4) ∧
      (∀ a b, a ≠ b → Disjoint (segment a).support.toFinset (segment b).support.toFinset) ∧
      (∀ a, ∀ v ∈ (segment a).support, D.dist centre v ≤ level + 4) := by
  classical
  have hstart (a : treeLevel D centre level) : D.dist centre a = level :=
    (Finset.mem_filter.mp a.property).2
  choose last he p hlen using fun a : treeLevel D centre level => hband a (hstart a)
  refine ⟨last, p, ?_, ?_, fun a => ⟨he a, hlen a⟩, ?_, ?_⟩
  · rwa [Fintype.card_coe]
  · rwa [Fintype.card_coe]
  · intro a b hab
    exact rough_band_walk_disjoint D hD (p a) (p b)
      (by rw [hstart, hlen, he]) (by rw [hstart, hlen, he]) ((hstart a).trans (hstart b).symm)
      (fun h => hab (Subtype.ext h))
  · intro a v hv
    have hh := D.dist_le ((treePath D hD centre a).append ((p a).takeUntil v hv))
    rw [Walk.length_append, treePath_length, hstart] at hh
    have hle := (p a).length_takeUntil_le_length hv
    rw [hlen] at hle
    omega

end CoulombR3.Section2

import CoulombR3.Section2.RankCore

/-!
# Summing weighted projections for rank propagation

The large-block argument counts the projections of a coordinate tuple by the
smaller graph they recover. Its cost is polynomial in the smaller graph's edge
count. The size cutoff or the exponential penalty controls this cost before the
Loomis–Whitney inequality is applied.
-/

open scoped BigOperators Classical

namespace CoulombR3.Section2

private theorem projectionPenalty_le (m q : ℕ) (hq : 1 ≤ q)
    {D lam : ℝ} (hD : 1 ≤ D) (hlam : 0 ≤ lam) {k : ℝ} (hk : 0 ≤ k)
    (hcut : k ≤ D ∨ 1 / (q * D) ≤ lam) :
    (1 + k) ^ m * Real.exp (-lam * k) ≤
      (Real.exp 1 * (m.factorial : ℝ) * (q : ℝ) ^ m) * (2 + D) ^ m := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hfact : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hexp : 1 ≤ Real.exp 1 := by simp
  have hqpow : 1 ≤ (q : ℝ) ^ m := one_le_pow₀ hqR
  rcases hcut with hsize | hdecay
  · calc
      _ ≤ (1 + k) ^ m * 1 := by
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith)) (by positivity)
      _ ≤ (2 + D) ^ m := by
        rw [mul_one]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hexp hfact) hqpow)
  · let L : ℝ := (q : ℝ) * D
    have hL : 1 ≤ L := by dsimp [L]; nlinarith
    have hLp : 0 < L := by linarith
    have hx : 0 ≤ (1 + k) / L := by positivity
    have hseries := Real.pow_div_factorial_le_exp ((1 + k) / L) hx m
    have hfacp : (0 : ℝ) < m.factorial := by positivity
    have hser := (div_le_iff₀ hfacp).mp hseries
    have hp :
        ((1 + k) / L) ^ m * Real.exp (-lam * k) ≤
          Real.exp 1 * m.factorial := by
      have harg : (1 + k) / L + -lam * k ≤ 1 := by
        have ha : 1 / L ≤ 1 := (div_le_iff₀ hLp).mpr (by simpa using hL)
        have hb := mul_le_mul_of_nonneg_right hdecay hk
        change 1 / L * k ≤ lam * k at hb
        rw [show (1 + k) / L = 1 / L + (1 / L) * k by ring]
        linarith
      calc
        _ ≤ (Real.exp ((1 + k) / L) * m.factorial) * Real.exp (-lam * k) :=
          mul_le_mul_of_nonneg_right hser (by positivity)
        _ = Real.exp ((1 + k) / L + -lam * k) * m.factorial := by
          rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) (by positivity)
    have hm := mul_le_mul_of_nonneg_right hp (show 0 ≤ L ^ m by positivity)
    rw [div_pow] at hm
    have hr :
        ((1 + k) ^ m / L ^ m) * Real.exp (-lam * k) * L ^ m =
          (1 + k) ^ m * Real.exp (-lam * k) := by
      field_simp
    rw [hr] at hm
    refine hm.trans ?_
    dsimp [L]
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

/-- A polynomial bound on the fibers of a projection map gives an ambient-independent
weighted sum bound under the size cutoff or the penalty condition. -/
theorem sum_projection_fibers_le
    {Y J : Type*} [Fintype Y] [Fintype J]
    (project : Y → J) (size : J → ℝ) (weight : J → ℝ)
    (hsize : ∀ j, 0 ≤ size j) (hw : ∀ j, 0 ≤ weight j)
    (m q : ℕ) (hq : 1 ≤ q) {A D lam : ℝ} (hA : 0 ≤ A)
    (hD : 1 ≤ D) (hlam : 0 ≤ lam)
    (hfiber : ∀ j, (Nat.card {y // project y = j} : ℝ) ≤ A * (1 + size j) ^ m)
    (hcut : 1 / (q * D) ≤ lam ∨ ∀ j, D < size j → weight j = 0) :
    (∑ y, Real.exp (-lam * size (project y)) * weight (project y)) ≤
      (A * (Real.exp 1 * (m.factorial : ℝ) * (q : ℝ) ^ m) * (2 + D) ^ m) *
        ∑ j, weight j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset J))
    (g := project) (fun _ _ => Finset.mem_univ _) _]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hcard : ((Finset.univ.filter (fun y => project y = j)).card : ℝ) =
      (Nat.card {y // project y = j} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum :
      (∑ y ∈ (Finset.univ : Finset Y).filter (fun y => project y = j),
        Real.exp (-lam * size (project y)) * weight (project y)) =
        (Nat.card {y // project y = j} : ℝ) * (Real.exp (-lam * size j) * weight j) := by
    rw [Finset.sum_congr rfl (g := fun _ => Real.exp (-lam * size j) * weight j)]
    · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    · intro y hy
      have heq : project y = j := (Finset.mem_filter.mp hy).2
      rw [heq]
  rw [hsum]
  by_cases hz : weight j = 0
  · simp [hz]
  have hjcut : size j ≤ D ∨ 1 / (q * D) ≤ lam := by
    rcases hcut with h | h
    · exact Or.inr h
    · exact Or.inl (le_of_not_gt fun hh => hz (h j hh))
  calc
    _ ≤ (A * (1 + size j) ^ m) * (Real.exp (-lam * size j) * weight j) :=
      mul_le_mul_of_nonneg_right (hfiber j) (mul_nonneg (Real.exp_pos _).le (hw j))
    _ = A * ((1 + size j) ^ m * Real.exp (-lam * size j)) * weight j := by ring
    _ ≤ _ := by
      have h := projectionPenalty_le m q hq hD hlam (hsize j) hjcut
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hA) (hw j)
      simpa only [mul_assoc] using hh


set_option maxHeartbeats 800000 in
/-- The summation in `eq:conditionalentropy` for one class of coordinate tuples.

The hypotheses on the projection fibers are the graph reconstruction step. The
projection is defined on the distinct retained tuples, so its fiber count does not
include the number of completions by an omitted coordinate.
-/
theorem sum_weight_le_of_projection_fibers
    {I J H : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H]
    (X : I → Type*) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (S : J → Finset I) (p m q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcover : ∀ i : I, (Finset.univ.filter (fun j : J => i ∈ S j)).card = p)
    (encode : H ↪ ((i : I) → X i))
    (Valid : ∀ j, ((i : S j) → X i.1) → Prop)
    (Y : J → Type*) [∀ j, Fintype (Y j)]
    (project : ∀ j, {y // Valid j y} → Y j)
    (size weight : ∀ j, Y j → ℝ)
    (hsize : ∀ j y, 0 ≤ size j y) (hw : ∀ j y, 0 ≤ weight j y)
    (W : H → ℝ) (hW : ∀ h, 0 ≤ W h)
    {A D lam : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D) (hlam : 0 ≤ lam)
    (hfiber : ∀ j z,
      (Nat.card {y // project j y = z} : ℝ) ≤ A * (1 + size j z) ^ m)
    (hcut : 1 / (q * D) ≤ lam ∨ ∀ j z, D < size j z → weight j z = 0)
    (hvalid : ∀ (h : H) (j : J), Valid j (fun i => encode h i.1))
    (hpoint : ∀ h,
      W h ^ p ≤ ∏ j, (let z := project j ⟨(fun i => encode h i.1), hvalid h j⟩
                    Real.exp (-lam * size j z) * weight j z)) :
    (∑ h, W h) ≤ ∏ j,
      ((A * (Real.exp 1 * (m.factorial : ℝ) * (q : ℝ) ^ m) * (2 + D) ^ m) *
        ∑ z, weight j z) ^ (1 / (p : ℝ)) := by
  classical
  let F : ∀ j, ((i : S j) → X i.1) → ℝ := fun j y =>
    if hy : Valid j y then
      Real.exp (-lam * size j (project j ⟨y, hy⟩)) * weight j (project j ⟨y, hy⟩)
    else 0
  have hF : ∀ j y, 0 ≤ F j y := by
    intro j y
    dsimp [F]
    split
    · exact mul_nonneg (Real.exp_pos _).le (hw _ _)
    · exact le_rfl
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hper : ∀ h, W h ≤ ∏ j, (F j (fun i => encode h i.1)) ^ (1 / (p : ℝ)) := by
    intro h
    rw [← finset_prod_rpow_nonneg _ _ (fun j _ => hF j _) _]
    have hprod : W h ^ p ≤ ∏ j, F j (fun i => encode h i.1) := by
      simpa [F, hvalid] using hpoint h
    have hpow := Real.rpow_le_rpow (pow_nonneg (hW h) _) hprod (by positivity : 0 ≤ 1 / (p : ℝ))
    rw [← Real.rpow_natCast, one_div, Real.rpow_rpow_inv (hW h) hpR.ne'] at hpow
    simpa only [one_div] using hpow
  let productWeight := fun x : (i : I) → X i =>
    ∏ j, (F j (fun i => x i.1)) ^ (1 / (p : ℝ))
  have hsub : (∑ h, productWeight (encode h)) ≤ ∑ x, productWeight x := by
    rw [← Finset.sum_image encode.injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hF j _) _)
  have hsum (j : J) :
      (∑ y, F j y) ≤
        (A * (Real.exp 1 * (m.factorial : ℝ) * (q : ℝ) ^ m) * (2 + D) ^ m) *
          ∑ z, weight j z := by
    simp only [F, Finset.sum_dite, Finset.sum_const_zero, add_zero]
    let Yvalid := (Finset.univ : Finset ((i : S j) → X i.1)).filter (Valid j)
    let e : Yvalid ≃ {y // Valid j y} :=
      Equiv.subtypeEquivRight fun y => by simp [Yvalid]
    let f : {y // Valid j y} → ℝ := fun y =>
      Real.exp (-lam * size j (project j y)) * weight j (project j y)
    change (∑ y : Yvalid, f (e y)) ≤ _
    rw [Fintype.sum_equiv e (fun y => f (e y)) f (fun _ => rfl)]
    exact sum_projection_fibers_le (project j) (size j) (weight j) (hsize j) (hw j)
        m q hq hA hD hlam (hfiber j) (by
          rcases hcut with h | h
          · exact Or.inl h
          · exact Or.inr (h j))
  calc
    (∑ h, W h) ≤ ∑ h, productWeight (encode h) := Finset.sum_le_sum fun h _ => hper h
    _ ≤ ∑ x, productWeight x := hsub
    _ ≤ ∏ j, (∑ y, F j y) ^ (1 / (p : ℝ)) :=
      loomis_whitney_projection X S p hp hcover F hF
    _ ≤ _ := real_prod_le_prod _ _ _
      (fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => hF _ _) _)
      (fun j _ => Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => hF _ _) (hsum j) (by positivity))


open Set SimpleGraph

variable {V S : Type*} {G : SimpleGraph V}

private theorem edgeEquivOn_of_walk
    {B : Type*} {K : SimpleGraph B} {v : B → V} {M : Finset V} {E : Set (Sym2 V)}
    (hM : ∀ b, v b ∉ M) (hE : ∀ ⦃b c⦄, K.Adj b c → s(v b, v c) ∈ E)
    {a b : B} (p : K.Walk a b) {e f : Sym2 V}
    (he : e ∈ E) (hf : f ∈ E) (ha : v a ∈ e) (hb : v b ∈ f) :
    edgeEquivOn E M e f := by
  induction p generalizing e with
  | nil =>
    exact Relation.EqvGen.rel _ _ ⟨he, hf, _, hM _, ha, hb⟩
  | @cons a c b adj p ih =>
    let g := s(v a, v c)
    have hg : g ∈ E := hE adj
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ ⟨he, hg, _, hM _, ha, Sym2.mem_mk_left _ _⟩)
      (ih hg (Sym2.mem_mk_right _ _) hb)

variable [Fintype V] [Fintype S]

set_option maxHeartbeats 1000000 in
/-- A retained chain is recovered as an equivalence class under joins at unmarked vertices.
The ambient edge set may already have had another coordinate deleted. -/
theorem chainCoordEdges_recovered
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {v | v ∉ M})
    (hC : 2 ≤ Nat.card C)
    (i : ChainIndex C.toSimpleGraph U)
    (E : Set (Sym2 V)) (hEH : E ⊆ (H : StampedSubgraph G S).sub.edgeSet)
    (hXE : chainCoordEdges (H : StampedSubgraph G S) C U i ⊆ E)
    {e : Sym2 V} (he : e ∈ chainCoordEdges (H : StampedSubgraph G S) C U i) :
    {f ∈ E | edgeEquivOn E (markSetV (H : StampedSubgraph G S) C M) e f} =
      chainCoordEdges (H : StampedSubgraph G S) C U i := by
  classical
  let Hs : StampedSubgraph G S := H
  let marks := markSetV Hs C M
  have hunmarked (v : C) (hv : v ∈ U) : (v.1.1 : V) ∉ marks := by
    intro hm
    obtain ⟨w, hw, heq⟩ := (mem_markSetV.mp hm)
    have hwv := blockVertexMap_injective Hs C heq
    subst w
    exact (show v ∉ M by simpa [hU] using hv) hw
  apply edgeEquivOn_class_eq he hXE
    (fun _ _ hx hy hjoin => chainCoordEdges_join_closed H C M U hU hx (hEH hy) hjoin)
  intro f hf
  cases i with
  | inr g =>
    have hsingle : chainCoordEdges Hs C U (Sum.inr g) =
        {Sym2.map (fun x : C => (x.1.1 : V))
          (Sym2.map (fun x : {x // x ∈ Uᶜ} => x.1) g)} := by
      simp [chainCoordEdges, chainExteriorEdges_inr, blockChainEdgesV, chainEdges]
      rfl
    have hef : e = f := by
      rw [hsingle] at he hf
      exact he.trans hf.symm
    subst f
    exact Relation.EqvGen.refl _
  | inl K =>
    let v : K → V := fun a => (a.1.1.1.1 : V)
    have hvM (a : K) : v a ∉ marks := hunmarked a.1.1 a.1.2
    have hvE {a b : K} (hab : K.toSimpleGraph.Adj a b) : s(v a, v b) ∈ E := by
      apply hXE
      left
      apply image_K_edgeSet_subset_blockChainEdgesV Hs C U K
      exact ⟨s(a, b), hab, rfl⟩
    have attach : ∀ x ∈ chainCoordEdges Hs C U (Sum.inl K),
        ∃ a : K, ∃ g ∈ E, v a ∈ g ∧ edgeEquivOn E marks g x := by
      intro x hx
      rcases hx with hb | hb
      · rcases hb with ⟨eC, heC, rfl⟩
        have hvtx : ∃ a : K, a.1.1 ∈ eC := by
          rcases heC.2 with h | h
          · obtain ⟨a, ha⟩ := h
            exact ⟨a, ha ▸ Sym2.out_fst_mem eC⟩
          · obtain ⟨a, ha⟩ := h
            exact ⟨a, ha ▸ Sym2.out_snd_mem eC⟩
        obtain ⟨a, ha⟩ := hvtx
        exact ⟨a, _, hXE (Or.inl ⟨eC, heC, rfl⟩),
          Sym2.mem_map.mpr ⟨_, ha, rfl⟩, Relation.EqvGen.refl _⟩
      · obtain ⟨u, ⟨a, hau⟩, hxOut⟩ := (mem_chainExteriorEdges_inl_iff Hs C U K).mp hb
        subst u
        let u : C := a.1.1
        let O := (outsideBlockGraph Hs C).connectedComponentMk u.1
        let vO : O → V := fun b => (b.1.1 : V)
        let aO : O := ⟨u.1, (O.mem_supp_iff _).mpr rfl⟩
        have hOM (b : O) : vO b ∉ marks := by
          intro h
          obtain ⟨w, hw, hb⟩ := mem_markSetV.mp h
          have hwB : w.1 = b.1 := Subtype.ext hb
          have hr : (outsideBlockGraph Hs C).Reachable u.1 w.1 := by
            rw [hwB, ← SimpleGraph.ConnectedComponent.eq]
            exact ((O.mem_supp_iff _).mp b.2).symm
          have huw := exterior_component_unique_block_vertex H C hr
          exact hunmarked u a.1.2 (mem_markSetV.mpr ⟨w, hw, congrArg (fun t : C => (t.1.1 : V)) huw.symm⟩)
        obtain ⟨w, huw⟩ := block_vertex_incident_edge Hs C hC u
        let g : Sym2 V := s(v a, (w.1.1 : V))
        have hg : g ∈ E := by
          apply hXE
          left
          refine ⟨s(u, w), ⟨huw, ?_⟩, rfl⟩
          rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(u, w)) with h | h
          · exact Or.inl ⟨a, h.symm⟩
          · have hu : (s(u, w) : Sym2 C).out.2 = u := by
              have hout : s((s(u, w) : Sym2 C).out.1, (s(u, w) : Sym2 C).out.2) = s(u, w) :=
                Quot.out_eq _
              have humem : u ∈ s((s(u, w) : Sym2 C).out.1, (s(u, w) : Sym2 C).out.2) :=
                hout.symm ▸ Sym2.mem_mk_left u w
              exact ((Sym2.mem_iff.mp humem).resolve_left (by simpa [h] using huw.ne)).symm
            exact Or.inr ⟨a, hu.symm⟩
        obtain ⟨xO, hxO, rfl⟩ := hxOut
        obtain ⟨p⟩ := O.connected_toSimpleGraph.preconnected aO xO.out.1
        have hOE {b c : O} (hbc : O.toSimpleGraph.Adj b c) : s(vO b, vO c) ∈ E := by
          apply hXE
          right
          exact (mem_chainExteriorEdges_inl_iff Hs C U K).mpr
            ⟨u, ⟨a, rfl⟩, ⟨s(b, c), hbc, rfl⟩⟩
        have hex : Sym2.map vO xO ∈ E := hXE (Or.inr
          ((mem_chainExteriorEdges_inl_iff Hs C U K).mpr ⟨u, ⟨a, rfl⟩, ⟨xO, hxO, rfl⟩⟩))
        exact ⟨a, g, hg, Sym2.mem_mk_left _ _,
          edgeEquivOn_of_walk hOM (fun {_ _} hab => hOE hab) p hg hex (Sym2.mem_mk_left _ _)
            (Sym2.mem_map.mpr ⟨_, Sym2.out_fst_mem xO, rfl⟩)⟩
    obtain ⟨a, ge, hge, hva, hege⟩ := attach e he
    obtain ⟨b, gf, hgf, hvb, hfgf⟩ := attach f hf
    obtain ⟨p⟩ := K.connected_toSimpleGraph.preconnected a b
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hege)
      (Relation.EqvGen.trans _ _ _ (edgeEquivOn_of_walk hvM (fun {_ _} hab => hvE hab) p hge hgf hva hvb) hfgf)


set_option maxHeartbeats 800000 in
/-- Count distinct retained tuples yielding a fixed stamped graph. The caller need only
supply the marked vertices and the chain edge sets. All other coordinates must
be determined by those chain edge sets and the fixed stamped graph. -/
theorem card_projected_tuples_le
    {Y L : Type*} [Fintype L] (J : ConnStampedSubgraph G S) (r : ℕ) (hr : 1 ≤ r)
    (marks : Y → Finset V) (chain : Y → L → Set (Sym2 V))
    (hmark : ∀ y, marks y ⊆ J.1.sub.verts.toFinset ∧ (marks y).card ≤ r)
    (hnonempty : ∀ y i, (chain y i).Nonempty)
    (hclass : ∀ y i e, e ∈ chain y i →
      e ∈ J.1.sub.edgeSet ∧
        {f ∈ J.1.sub.edgeSet | edgeEquivOn J.1.sub.edgeSet (marks y) e f} = chain y i)
    (hrecover : Function.Injective chain) :
    Nat.card Y ≤ (r + 1) * 2 ^ Fintype.card L * (edgeCount J.1 + 1) ^ (r + Fintype.card L) := by
  classical
  let markChoices := J.1.sub.verts.toFinset.powerset.filter fun M => M.card ≤ r
  let k := edgeCount J.1
  let d := Fintype.card L
  choose edge hedge using hnonempty
  let encode : Y → markChoices × (L → J.1.sub.edgeSet) := fun y =>
    (⟨marks y, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hmark y).1, (hmark y).2⟩⟩,
      fun i => ⟨edge y i, (hclass y i _ (hedge y i)).1⟩)
  have hinj : Function.Injective encode := by
    intro y z h
    have hm := congrArg (fun a : markChoices × (L → J.1.sub.edgeSet) => a.1.1) h
    apply hrecover
    funext i
    have he := congrArg (fun a : markChoices × (L → J.1.sub.edgeSet) => (a.2 i).1) h
    change marks y = marks z at hm
    change edge y i = edge z i at he
    rw [← (hclass y i _ (hedge y i)).2, ← (hclass z i _ (hedge z i)).2, hm, he]
  have hcard := Nat.card_le_card_of_injective encode hinj
  have hE : Fintype.card J.1.sub.edgeSet = k := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  rw [Nat.card_eq_fintype_card (α := markChoices × (L → J.1.sub.edgeSet)), Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fun, hE] at hcard
  calc
    _ ≤ markChoices.card * k ^ d := hcard
    _ ≤ markChoices.card * (2 * k) ^ d := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := card_markOrientationData_le J r d hr


/-- Stamps determine a connected stamped graph as soon as it has an edge. -/
private theorem connected_eq_of_stamp_eq
    {H J : ConnStampedSubgraph G S} (hH : H.1.sub.edgeSet.Nonempty)
    (heq : H.1.stamp = J.1.stamp) : H = J := by
  apply Subtype.ext
  have hEdge : H.1.sub.edgeSet = J.1.sub.edgeSet := by
    ext e
    rw [← H.1.stamp_support, ← J.1.stamp_support, heq]
  have hJ : J.1.sub.edgeSet.Nonempty := hEdge ▸ hH
  have hSupp : H.1.sub.support = J.1.sub.support := by
    ext v
    simp only [SimpleGraph.Subgraph.mem_support, ← SimpleGraph.Subgraph.mem_edgeSet]
    rw [hEdge]
  refine StampedSubgraph.ext ?_ heq
  apply SimpleGraph.Subgraph.ext
  · rw [verts_eq_support_of_connected_of_edgeSet_nonempty H.1 H.2 hH,
      verts_eq_support_of_connected_of_edgeSet_nonempty J.1 J.2 hJ, hSupp]
  · funext u v
    exact propext (by rw [← SimpleGraph.Subgraph.mem_edgeSet,
      ← SimpleGraph.Subgraph.mem_edgeSet, hEdge])

/-- The retained tuples after deleting one coordinate determine the entire smaller
stamped graph. -/
theorem stampedPartition_projection_recovers
    {I : Type*} [Fintype I] (H₁ H₂ J₁ J₂ : ConnStampedSubgraph G S)
    (coord₁ coord₂ : I → Set (Sym2 V)) (omitted : I)
    (hsub₁ : J₁.1 ≤ H₁.1) (hsub₂ : J₂.1 ≤ H₂.1)
    (hne : J₁.1.sub.edgeSet.Nonempty)
    (hcover₁ : J₁.1.sub.edgeSet = ⋃ i : {i : I // i ≠ omitted}, coord₁ i.1)
    (hcover₂ : J₂.1.sub.edgeSet = ⋃ i : {i : I // i ≠ omitted}, coord₂ i.1)
    (hagree : ∀ i ≠ omitted, ∀ e,
      (if e ∈ coord₁ i then H₁.1.stamp e else none) =
        (if e ∈ coord₂ i then H₂.1.stamp e else none)) :
    J₁ = J₂ := by
  classical
  apply connected_eq_of_stamp_eq hne
  funext e
  have recoverStamp {H J : ConnStampedSubgraph G S} {X : I → Set (Sym2 V)}
      (hsub : J.1 ≤ H.1) (hcover : J.1.sub.edgeSet = ⋃ i : {i : I // i ≠ omitted}, X i.1) :
      ∀ ⦃s : S⦄, J.1.stamp e = some s ↔
        ∃ i ≠ omitted, (if e ∈ X i then H.1.stamp e else none) = some s := by
    intro s
    constructor
    · intro he
      have hes := StampedSubgraph.mem_edgeSet_of_stamp_eq_some he
      rw [hcover, Set.mem_iUnion] at hes
      obtain ⟨i, hi⟩ := hes
      exact ⟨i.1, i.2, by rw [ite_eq_left hi, hsub.2 e (by simp [he]), he]⟩
    · rintro ⟨i, hi, h⟩
      by_cases hm : e ∈ X i
      · have hes : e ∈ J.1.sub.edgeSet := by
          rw [hcover, Set.mem_iUnion]
          exact ⟨⟨i, hi⟩, hm⟩
        simpa [hm, hsub.2 e ((J.1.stamp_support e).mpr hes)] using h
      · simp [hm] at h
  have hsome (s : S) : J₁.1.stamp e = some s ↔ J₂.1.stamp e = some s := by
    rw [recoverStamp hsub₁ hcover₁, recoverStamp hsub₂ hcover₂]
    constructor <;> rintro ⟨i, hi, he⟩ <;> exact ⟨i, hi, by simpa [hagree i hi e] using he⟩
  cases h₁ : J₁.1.stamp e with
  | none =>
    cases h₂ : J₂.1.stamp e with
    | none => rfl
    | some s => simpa [h₁] using (hsome s).mpr h₂
  | some s => exact ((hsome s).mp h₁).symm


set_option maxHeartbeats 2000000 in
/-- Uniform rank-sum bound for one class of stamped graphs sharing the same list of
deletion ranks. The special coordinate is the one which may contain exterior
branches attached directly at marks. -/
theorem sum_class_le_of_stamped_partitions
    {I : Type} [Fintype I] [DecidableEq I]
    (T : Finset (ConnStampedSubgraph G S)) (special : I)
    (p r : ℕ) (hp : 1 ≤ p) (hr : 1 ≤ r) (hcard : Fintype.card I = p + 1)
    (F : Finset (Sym2 V)) (jRank : I → ℕ)
    (marks : T → Finset V) (X : T → I → Set (Sym2 V))
    (J : T → I → ConnStampedSubgraph G S)
    (hJ : ∀ H, IsExactCover H.1 p (J H))
    (hJedge : ∀ H i, (J H i).1.sub.edgeSet = H.1.1.sub.edgeSet \ X H i)
    (hXsub : ∀ H i, X H i ⊆ H.1.1.sub.edgeSet)
    (hXdisj : ∀ H, Pairwise (fun i j => Disjoint (X H i) (X H j)))
    (hXcover : ∀ H, Set.iUnion (X H) = H.1.1.sub.edgeSet)
    (hRank : ∀ H i, stampedRank F (J H i).1 = jRank i)
    (hMarks : ∀ H i, marks H ⊆ (J H i).1.sub.verts.toFinset ∧ (marks H).card ≤ r)
    (hClass : ∀ H i j, j ≠ i → j ≠ special → ∀ e ∈ X H j,
      {f ∈ (J H i).1.sub.edgeSet | edgeEquivOn (J H i).1.sub.edgeSet (marks H) e f} = X H j)
    (hXne : ∀ H i, (X H i).Nonempty)
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    {D lam₀ : ℝ} (hD : 1 ≤ D) (hlam₀ : 0 ≤ lam₀)
    (hQ : SatisfiesExactCover (penalizedWeight lam₀ W))
    (hcut : 1 / D ≤ lam₀ ∨ ∀ H : ConnStampedSubgraph G S, D < (edgeCount H.1 : ℝ) → W H = 0) :
    let m := r + Fintype.card I
    let A : ℝ := ((r + 1) * 2 ^ Fintype.card I : ℕ)
    (∑ H : T, W H.1) ≤
      ∏ i, ((A * (Real.exp 1 * (m.factorial : ℝ) * (p : ℝ) ^ m) * (2 + D) ^ m) *
        rankSum F W (jRank i)) ^ (1 / (p : ℝ)) := by
  classical
  dsimp
  let coords : T → I → Sym2 V → Option S := fun H i e =>
    if e ∈ X H i then H.1.1.stamp e else none
  have hcoords (H : T) (i : I) (e : Sym2 V) : coords H i e ≠ none ↔ e ∈ X H i := by
    by_cases he : e ∈ X H i
    · simp [coords, he, (H.1.1.stamp_support e).mpr (hXsub H i he)]
    · simp [coords, he]
  have hstamp : Function.Injective coords := by
    intro H K heq
    apply Subtype.ext
    have hHne : H.1.1.sub.edgeSet.Nonempty := (hXne H special).mono (hXsub H special)
    apply connected_eq_of_stamp_eq hHne
    funext e
    by_cases he : e ∈ H.1.1.sub.edgeSet
    · rw [← hXcover H, Set.mem_iUnion] at he
      obtain ⟨i, hi⟩ := he
      have hn : coords K i e ≠ none := by rw [← heq]; exact (hcoords H i e).mpr hi
      have hk := (hcoords K i e).mp hn
      simpa [coords, hi, hk] using congrFun (congrFun heq i) e
    · have heK : e ∉ K.1.1.sub.edgeSet := by
        rw [← hXcover K, Set.mem_iUnion]
        rintro ⟨i, hi⟩
        have hn : coords H i e ≠ none := by rw [heq]; exact (hcoords K i e).mpr hi
        exact he (hXsub H i ((hcoords H i e).mp hn))
      rw [H.1.1.stamp_eq_none_of_not_mem he, K.1.1.stamp_eq_none_of_not_mem heK]
  let kept : I → Finset I := fun i => Finset.univ.erase i
  let Valid (i : I) (x : (j : kept i) → Sym2 V → Option S) :=
    ∃ H : T, (fun j : kept i => coords H j.1) = x
  let source (i : I) (x : {x // Valid i x}) : T := Classical.choose x.2
  have hsource (i : I) (x : {x // Valid i x}) : (fun j : kept i => coords (source i x) j.1) = x.1 :=
    Classical.choose_spec x.2
  have hcomp (H : T) (i : I) :
      (J H i).1.sub.edgeSet = ⋃ j : {j : I // j ≠ i}, X H j.1 := by
    rw [hJedge]
    ext e
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨he, hnot⟩
      rw [← hXcover H, Set.mem_iUnion] at he
      obtain ⟨j, hj⟩ := he
      exact ⟨⟨j, fun h => hnot (h ▸ hj)⟩, hj⟩
    · rintro ⟨j, he⟩
      exact ⟨hXsub H j.1 he, fun hi => (Set.disjoint_left.mp (hXdisj H j.2)) he hi⟩
  let Y (i : I) := {K : ConnStampedSubgraph G S // stampedRank F K.1 = jRank i}
  let project (i : I) (x : {x // Valid i x}) : Y i := ⟨J (source i x) i, hRank _ _⟩
  have hrecovery (i : I) (x : {x // Valid i x}) (H : T)
      (hx : (fun j : kept i => coords H j.1) = x.1) : (project i x).1 = J H i := by
    apply stampedPartition_projection_recovers (source i x).1 H.1 (J (source i x) i) (J H i)
      (X (source i x)) (X H) i ((hJ _).1 i) ((hJ H).1 i)
    · rw [← Set.ncard_pos (Set.toFinite _)]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one ((hJ _).2.1 i)
    · exact hcomp _ _
    · exact hcomp _ _
    · intro j hj e
      exact congrFun (congrFun ((hsource i x).trans hx.symm) ⟨j, by simp [kept, hj]⟩) e
  let m := r + Fintype.card I
  let A : ℝ := ((r + 1) * 2 ^ Fintype.card I : ℕ)
  have hfiber (i : I) (z : Y i) :
      (Nat.card {y // project i y = z} : ℝ) ≤ A * (1 + (edgeCount z.1.1 : ℝ)) ^ m := by
    let L := {j : I // j ≠ i ∧ j ≠ special}
    let Yz := {y // project i y = z}
    let src : Yz → T := fun y => source i y.1
    have htarget (y : Yz) : J (src y) i = z.1 := congrArg Subtype.val y.2
    let chain : Yz → L → Set (Sym2 V) := fun y j => X (src y) j.1
    have hrec : Function.Injective chain := by
      intro y y' hchain
      apply Subtype.ext
      apply Subtype.ext
      rw [← hsource i y.1, ← hsource i y'.1]
      funext j e
      have hji : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
      have hXeq : X (src y) j.1 = X (src y') j.1 := by
        by_cases hj : j.1 = special
        · have hres (a : Yz) :
              X (src a) j.1 = z.1.1.sub.edgeSet \ ⋃ l : L, chain a l := by
            ext e'
            rw [Set.mem_sdiff, Set.mem_iUnion, ← htarget a, hcomp]
            constructor
            · intro he'
              refine ⟨Set.mem_iUnion.mpr ⟨⟨j, hji⟩, he'⟩, ?_⟩
              rintro ⟨l, hl⟩
              have hne : j.1 ≠ l.1 := fun h => l.2.2 (h.symm.trans hj)
              exact (Set.disjoint_left.mp (hXdisj _ hne)) he' hl
            · rintro ⟨he', hnot⟩
              obtain ⟨l, hl⟩ := Set.mem_iUnion.mp he'
              by_cases hl' : l.1 = special
              · simpa [hj, hl'] using hl
              · exact (hnot ⟨⟨l.1, l.2, hl'⟩, hl⟩).elim
          rw [hres y, hres y', hchain]
        · exact congrFun hchain ⟨j, hji, hj⟩
      by_cases he : e ∈ X (src y) j.1
      · have he' : e ∈ X (src y') j.1 := hXeq ▸ he
        have hjmem (a : Yz) (ha : e ∈ X (src a) j.1) : e ∈ (J (src a) i).1.sub.edgeSet := by
          rw [hcomp]
          exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, ha⟩
        change coords (src y) j.1 e = coords (src y') j.1 e
        rw [show coords (src y) j.1 e = (src y).1.1.stamp e by simp [coords, he],
          show coords (src y') j.1 e = (src y').1.1.stamp e by simp [coords, he'],
          ((hJ (src y)).1 i).2 e (((J (src y) i).1.stamp_support e).mpr (hjmem y he)),
          ((hJ (src y')).1 i).2 e (((J (src y') i).1.stamp_support e).mpr (hjmem y' he')),
          htarget y, htarget y']
      · have he' : e ∉ X (src y') j.1 := hXeq ▸ he
        change coords (src y) j.1 e = coords (src y') j.1 e
        simp [coords, he, he']
    have hb := card_projected_tuples_le z.1 r hr (fun y : Yz => marks (src y)) chain
      (fun y => by rw [← htarget y]; exact hMarks _ _)
      (fun y j => hXne _ _) (fun y j e he => by
        rw [← htarget y]
        refine ⟨?_, hClass _ _ _ j.2.1 j.2.2 _ he⟩
        rw [hcomp]
        exact Set.mem_iUnion.mpr ⟨⟨j.1, j.2.1⟩, he⟩) hrec
    have hL : Fintype.card L ≤ Fintype.card I :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    have hb' : Nat.card Yz ≤ (r + 1) * 2 ^ Fintype.card I *
        (edgeCount z.1.1 + 1) ^ m :=
      hb.trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hL))
        (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_left hL _)))
    dsimp only [A]
    exact_mod_cast (show Nat.card Yz ≤ (r + 1) * 2 ^ Fintype.card I *
      (1 + edgeCount z.1.1) ^ m by simpa only [Nat.add_comm 1] using hb')
  have hcover : ∀ k : I, (Finset.univ.filter fun j => k ∈ kept j).card = p := by
    intro k
    rw [show Finset.univ.filter (fun j => k ∈ kept j) = Finset.univ.erase k by
      ext j; simp [kept, ne_comm]]
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, hcard]
    omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hbound := sum_weight_le_of_projection_fibers
    (fun _ : I => Sym2 V → Option S) kept p m p hp hp hcover ⟨coords, hstamp⟩ Valid Y project
    (fun _ z => (edgeCount z.1.1 : ℝ)) (fun _ z => W z.1) (fun _ _ => by positivity)
    (fun _ z => hW z.1) (fun H : T => W H.1) (fun H => hW H.1)
    (A := A) (lam := lam₀ / p) (by dsimp [A]; positivity) hD (div_nonneg hlam₀ hpR.le) hfiber
    (by
      rcases hcut with h | h
      · left
        rw [show 1 / ((p : ℝ) * D) = (1 / D) / p by ring]
        exact div_le_div_of_nonneg_right h hpR.le
      · exact Or.inr fun _ z hz => h z.1 hz)
    (fun H _ => ⟨H, rfl⟩)
    (by
      intro H
      have hw := exactCover_weighted_pow_le H.1 (J H) (X H) p hp hcard (hJ H)
        (hJedge H) (hXsub H) (hXdisj H) (hXcover H) lam₀ hlam₀ W hW hQ
      refine hw.trans_eq (Finset.prod_congr rfl ?_)
      intro i _
      have heq := hrecovery i ⟨fun j => coords H j.1, ⟨H, rfl⟩⟩ H rfl
      change Real.exp (-(lam₀ * (edgeCount (J H i).1 : ℝ) / ↑p)) * W (J H i) =
        Real.exp (-(lam₀ / ↑p) * (edgeCount (project i _).1.1 : ℝ)) * W (project i _).1
      rw [heq]
      congr 2
      ring)
  have hrankSum (i : I) : (∑ z : Y i, W z.1) = rankSum F W (jRank i) := by
    rw [rankSum_def, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun x => by simp) W).symm
  simpa only [hrankSum, m, A, Finset.univ_eq_attach] using hbound


/-- Every marked block vertex survives deletion of a chain or of the marked exterior. -/
theorem marks_subset_largeBlockJ
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph H.1).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {v | v ∉ M})
    (hMcard : 2 ≤ M.card) (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (i : Option (ChainIndex C.toSimpleGraph U)) :
    markSetV H.1 C M ⊆ (largeBlockJ H.1 C M U i).sub.verts.toFinset := by
  classical
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_markSetV.mp hv
  apply Set.mem_toFinset.mpr
  cases i with
  | none =>
    exact (fullBlockSubgraph_le_largeBlockJ_none H.1 C M U
      (two_le_natCard_of_edgeSet_nonempty C.toSimpleGraph hEdge)).1 ⟨x, by simp, rfl⟩
  | some i =>
    cases i with
    | inr i => exact blockVertex_mem_largeBlockJ_some_inr_verts H C M U i hEdge x
    | inl K =>
      rw [largeBlockJ_some_inl_verts_eq H C M U hU K hMcard hGconn hnoBridge hdeg hEdge]
      have hxC : x ∈ componentComplementSet C.toSimpleGraph U K := by
        intro h
        have hxU := componentVertices_subset C.toSimpleGraph U K h
        exact (show x ∉ M by simpa [hU] using hxU) hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hxC⟩, exteriorSubgraph_self_mem_verts H.1 C x⟩

/-- The same marks survive when one deleted chain is grouped with the marked exterior. -/
theorem marks_subset_largeBlockJEq
    (H : ConnStampedSubgraph G S)
    (C : (blockGraph H.1).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {v | v ∉ M})
    (hMcard : 2 ≤ M.card) (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (i₀ i : ChainIndex C.toSimpleGraph U) :
    markSetV H.1 C M ⊆ (largeBlockJEq H.1 C M U i₀ i).sub.verts.toFinset := by
  classical
  have keep := marks_subset_largeBlockJ H C M U hU hMcard hGconn hnoBridge hdeg hEdge
  by_cases hi : i = i₀
  · subst i
    intro v hv
    apply Set.mem_toFinset.mpr
    cases i₀ with
    | inr e =>
      rw [largeBlockJEq_some_inr_verts_eq_none H C M U e hEdge]
      exact Set.mem_toFinset.mp (keep none hv)
    | inl K =>
      rw [largeBlockJEq_some_inl_verts_eq_inter H C M U hU K hMcard hGconn hnoBridge hdeg hEdge]
      exact ⟨Set.mem_toFinset.mp (keep (some (Sum.inl K)) hv), Set.mem_toFinset.mp (keep none hv)⟩
  · rw [show largeBlockJEq H.1 C M U i₀ i = largeBlockJ H.1 C M U (some i) by
          simp only [largeBlockJEq, largeBlockJ, largeBlockCoordEdgesEq, largeBlockCoordEdges, hi, ite_false]]
    exact keep (some i)

/-- Deleting one coordinate preserves every other ordinary chain as a class in the
retained graph. -/
theorem largeBlockJ_recovers_chain
    (H : ConnStampedSubgraph G S) (C : (blockGraph H.1).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {v | v ∉ M}) (hC : 2 ≤ Nat.card C)
    (i : Option (ChainIndex C.toSimpleGraph U)) (j : ChainIndex C.toSimpleGraph U)
    (hji : some j ≠ i) {e : Sym2 V} (he : e ∈ chainCoordEdges H.1 C U j) :
    let E := (largeBlockJ H.1 C M U i).sub.edgeSet
    {f ∈ E | edgeEquivOn E (markSetV H.1 C M) e f} = chainCoordEdges H.1 C U j := by
  classical
  apply chainCoordEdges_recovered H C M U hU hC _ _ _ _ he
  · rw [largeBlockJ_edgeSet]
    exact Set.sdiff_subset
  · intro x hx
    have hx' : x ∈ largeBlockCoordEdges H.1 C M U (some j) := hx
    have hsub : x ∈ H.1.sub.edgeSet := by
      rw [← largeBlockCoordEdges_iUnion H C M U hU]
      exact Set.mem_iUnion.mpr ⟨_, hx'⟩
    rw [largeBlockJ_edgeSet]
    exact ⟨hsub, fun h => Set.disjoint_left.mp (largeBlockCoordEdges_disjoint H C M U hU hji) hx' h⟩

theorem largeBlockJEq_recovers_chain
    (H : ConnStampedSubgraph G S) (C : (blockGraph H.1).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {v | v ∉ M}) (hC : 2 ≤ Nat.card C)
    (i₀ i j : ChainIndex C.toSimpleGraph U)
    (hji : j ≠ i) (hj₀ : j ≠ i₀) {e : Sym2 V} (he : e ∈ chainCoordEdges H.1 C U j) :
    let E := (largeBlockJEq H.1 C M U i₀ i).sub.edgeSet
    {f ∈ E | edgeEquivOn E (markSetV H.1 C M) e f} = largeBlockCoordEdgesEq H.1 C M U i₀ j := by
  classical
  rw [largeBlockCoordEdgesEq, ite_eq_right_iff.mpr (fun h => (hj₀ h).elim)]
  apply chainCoordEdges_recovered H C M U hU hC _ _ _ _ he
  · rw [largeBlockJEq_edgeSet]
    exact Set.sdiff_subset
  · intro x hx
    have hx' : x ∈ largeBlockCoordEdgesEq H.1 C M U i₀ j := by
      simpa [largeBlockCoordEdgesEq, hj₀] using hx
    have hsub : x ∈ H.1.sub.edgeSet := by
      rw [← largeBlockCoordEdgesEq_iUnion H C M U hU i₀]
      exact Set.mem_iUnion.mpr ⟨_, hx'⟩
    rw [largeBlockJEq_edgeSet]
    exact ⟨hsub, fun h =>
      Set.disjoint_left.mp (largeBlockCoordEdgesEq_disjoint H C M U hU i₀ hji) hx' h⟩


private structure DeletionPartition (H : ConnStampedSubgraph G S) (p r : ℕ)
    (I : Type*) [Fintype I] (special : I) where
  marks : Finset V
  X : I → Set (Sym2 V)
  J : I → ConnStampedSubgraph G S
  cover : IsExactCover H p J
  edgeSet : ∀ i, (J i).1.sub.edgeSet = H.1.sub.edgeSet \ X i
  disjoint : Pairwise fun i j => Disjoint (X i) (X j)
  union_eq : Set.iUnion X = H.1.sub.edgeSet
  marks_survive : ∀ i, marks ⊆ (J i).1.sub.verts.toFinset
  marks_card : marks.card ≤ r
  recover : ∀ i j, j ≠ i → j ≠ special → ∀ e ∈ X j,
    {f ∈ (J i).1.sub.edgeSet | edgeEquivOn (J i).1.sub.edgeSet marks e f} = X j
  nonempty : ∀ i, (X i).Nonempty

private def DeletionPartition.reindex {H : ConnStampedSubgraph G S} {p r : ℕ}
    {I L : Type*} [Fintype I] [Fintype L] {a : I}
    (B : DeletionPartition H p r I a) (e : L ≃ I) :
    DeletionPartition H p r L (e.symm a) where
  marks := B.marks
  X := B.X ∘ e
  J := B.J ∘ e
  cover := by
    refine ⟨fun i => B.cover.1 _, fun i => B.cover.2.1 _, ?_⟩
    intro edge he
    exact (Nat.card_congr (e.subtypeEquiv (p := fun i => edge ∈ (B.J (e i)).1.sub.edgeSet)
      (q := fun i => edge ∈ (B.J i).1.sub.edgeSet) (fun _ => Iff.rfl))).trans (B.cover.2.2 edge he)
  edgeSet i := B.edgeSet _
  disjoint := fun _ _ h => B.disjoint (e.injective.ne h)
  union_eq := by
    rw [← B.union_eq]
    ext f
    simp only [Set.mem_iUnion, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
  marks_survive i := B.marks_survive _
  marks_card := B.marks_card
  recover := by
    intro i j hji hja f hf
    apply B.recover _ _ (e.injective.ne hji) _ _ hf
    intro he
    exact hja (by simpa using congrArg e.symm he)
  nonempty i := B.nonempty _

private lemma sum_chain_rank_values {I : Type*} [Fintype I] (B : Finset I)
    (φ : ℕ → ℝ) (g : ℕ) :
    (∑ i : I, φ (if i ∈ B then g - 2 else g - 1)) =
      ((Fintype.card I - B.card : ℕ) : ℝ) * φ (g - 1) + (B.card : ℝ) * φ (g - 2) := by
  classical
  simp only [apply_ite φ, Finset.sum_ite, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [show Finset.univ.filter (fun i => i ∉ B) = Finset.univ \ B by ext i; simp,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  ac_rfl

omit [Fintype S] in
private lemma DeletionPartition.toFin
    {H : ConnStampedSubgraph G S} {p r R g K : ℕ}
    {I : Type*} [Fintype I] {a : I}
    (B : DeletionPartition H p r I a) (hcard : Fintype.card I = p + 1)
    (hp : 1 ≤ p) (hpR : p ≤ 3 * R)
    (F : Finset (Sym2 V)) (φ : ℕ → ℝ) (ε : ℝ)
    (hRank : ∀ i, K ≤ stampedRank F (B.J i).1 ∧ stampedRank F (B.J i).1 < g)
    (hSum : ((p : ℝ) + ε) * φ g ≤ ∑ i, φ (stampedRank F (B.J i).1)) :
    ∃ (q : Fin (3 * R + 1)) (a' : Fin (q.1 + 1))
      (B' : DeletionPartition H q.1 r (Fin (q.1 + 1)) a'),
      1 ≤ q.1 ∧
      (∀ i, K ≤ stampedRank F (B'.J i).1 ∧ stampedRank F (B'.J i).1 < g) ∧
      ((q.1 : ℝ) + ε) * φ g ≤ ∑ i, φ (stampedRank F (B'.J i).1) := by
  classical
  let e : Fin (p + 1) ≃ I := (finCongr hcard.symm).trans (Fintype.equivFin I).symm
  refine ⟨⟨p, by omega⟩, e.symm a, B.reindex e, hp, fun i => hRank (e i), ?_⟩
  exact hSum.trans_eq (Fintype.sum_equiv e
    (fun i => φ (stampedRank F (B.J (e i)).1))
    (fun i => φ (stampedRank F (B.J i).1)) (by intro; rfl)).symm


set_option maxHeartbeats 2400000 in
private lemma exists_largeBlockPartition
    (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S) {K R g : ℕ}
    (hK : 1 ≤ K) (hg5K : 5 * K ≤ g) (hgR : g ≤ R)
    (hg : stampedRank F H.1 = g) (hlarge : ¬ HasSmallBlocks F H g)
    (φ : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ cubeGap1 g) (hε2 : ε ≤ cubeGap2 g)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ)) :
    ∃ (q : Fin (3 * R + 1)) (a : Fin (q.1 + 1))
      (B : DeletionPartition H q.1 (2 * R) (Fin (q.1 + 1)) a),
      1 ≤ q.1 ∧
      (∀ i, K ≤ stampedRank F (B.J i).1 ∧ stampedRank F (B.J i).1 < g) ∧
      ((q.1 : ℝ) + ε) * φ g ≤ ∑ i, φ (stampedRank F (B.J i).1) := by
  classical
  have hg5 : 5 ≤ g := by omega
  obtain ⟨C, hC⟩ :
      ∃ C : (blockGraph H.1).ConnectedComponent, (g : ℝ) / 5 ≤ (blockRank F H.1 C : ℝ) := by
    simpa [HasSmallBlocks, hg, true_and, not_forall, not_lt] using hlarge
  let h := blockRank F H.1 C
  have hgh : g ≤ 5 * h := by
    exact_mod_cast (show (g : ℝ) ≤ 5 * (h : ℝ) by linarith)
  have hKh : K ≤ h := by omega
  have hhg : h ≤ g := by simpa [h, hg] using blockRank_le_stampedRank F H C
  have hhpos : 0 < h := by omega
  have hEdge := block_edgeSet_nonempty_of_blockRank_pos F H.1 C hhpos
  have htwo := two_le_natCard_of_edgeSet_nonempty C.toSimpleGraph hEdge
  obtain ⟨M, hMsub, hMcard, hMmax⟩ := exists_blockMarks F H C htwo
  have hmark := blockMarks_card_le F H C hhpos (by simpa [hg] using hg5) M hMsub hMcard hMmax
  have hmr : (markSetV H.1 C M).card ≤ 2 * R := (Finset.card_image_le).trans (by omega)
  have hGconn := C.connected_toSimpleGraph
  have hnoBridge := blockComponent_no_bridge H.1 C
  have hHigh : blockHighDegreeVertices H.1 C ⊆ M :=
    fun _ hv => hMsub (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2 :=
    fun v hv => block_unmarked_degree_eq_two H.1 C M hEdge hHigh hv
  let U : Set C := {v | v ∉ M}
  let I := ChainIndex C.toSimpleGraph U
  let d := Nat.card I
  let f := blockDistinguished F H.1 C
  obtain ⟨hd2, hfd, hdf⟩ := chain_count_parameters F H g hg C M U rfl hMsub hMcard hMmax
    hGconn hdeg hEdge hhpos hg5
  change 2 ≤ d at hd2
  change f ≤ d at hfd
  change d + f ≤ g + 2 * h - 3 at hdf
  have hdR : d ≤ 3 * R := by omega
  have hdcard : Fintype.card I = d := Nat.card_eq_fintype_card.symm
  let D := distinguishedChainFinset F H C U
  have hDcard : D.card = f := distinguishedChainFinset_card F H C M U rfl hMsub
  let J := largeBlockJConn H C M U rfl hMcard hGconn hnoBridge hdeg hEdge
  let X := largeBlockCoordEdges H.1 C M U
  have hj (i : I) : stampedRank F (J (some i)).1 = if i ∈ D then g - 2 else g - 1 :=
    largeBlockJ_chain_rank_group F H C M U rfl i hMcard hGconn hnoBridge hdeg hEdge hMsub g hg
  have hsome : (∑ i : I, φ (stampedRank F (J (some i)).1)) =
      ((d - f : ℕ) : ℝ) * φ (g - 1) + (f : ℝ) * φ (g - 2) := by
    simp_rw [hj]
    rw [sum_chain_rank_values, hdcard, hDcard]
  have hsomeRange (i : I) : K ≤ stampedRank F (J (some i)).1 ∧ stampedRank F (J (some i)).1 < g := by
    rw [hj i]
    split <;> omega
  by_cases hlt : h < g
  · have hlt' : blockRank F H.1 C < stampedRank F H.1 := by simpa [h, hg] using hlt
    let B : DeletionPartition H d (2 * R) (Option I) none :=
      { marks := markSetV H.1 C M
        X := X
        J := J
        cover := largeBlockJConn_exactCover F H C M U rfl hMcard hGconn hnoBridge hdeg hEdge hMsub hlt'
        edgeSet := largeBlockJ_edgeSet H.1 C M U
        disjoint := largeBlockCoordEdges_disjoint H C M U rfl
        union_eq := largeBlockCoordEdges_iUnion H C M U rfl
        marks_survive := marks_subset_largeBlockJ H C M U rfl hMcard hGconn hnoBridge hdeg hEdge
        marks_card := hmr
        recover := by
          intro i j hji hj e he
          cases j with
          | none => exact (hj rfl).elim
          | some j => exact largeBlockJ_recovers_chain H C M U rfl htwo i j hji he
        nonempty := largeBlockCoordEdges_nonempty F H C M U hMsub hEdge hlt' }
    have hnone : stampedRank F (J none).1 = h :=
      largeBlockJ_none_rank F H C M U rfl htwo hMsub
    apply B.toFin (by rw [Fintype.card_option, hdcard]) (by omega) hdR F φ ε
    · intro i
      cases i with
      | none => exact ⟨hnone.symm ▸ hKh, hnone.symm ▸ hlt⟩
      | some i => exact hsomeRange i
    · change _ ≤ ∑ i : Option I, φ (stampedRank F (J i).1)
      rw [Fintype.sum_option, hnone, hsome]
      have hm := option_slot_mass_lower φ K R g h d f ε hε hK hg5 hgR hKh hhg hg5K hgh
        hφpos hscale hdf hfd (by omega : 0 < d) hε1 hε2
      linarith
  · have hEq : h = g := by omega
    have hTop : stampedRank F H.1 = blockRank F H.1 C := hg.trans hEq.symm
    have hI : Nonempty I := Fintype.card_pos_iff.mp (by rw [hdcard]; omega)
    let i₀ : I := Classical.choice hI
    let J' := largeBlockJEqConn H C M U rfl i₀ hMcard hGconn hnoBridge hdeg hEdge
    let B : DeletionPartition H (d - 1) (2 * R) I i₀ :=
      { marks := markSetV H.1 C M
        X := largeBlockCoordEdgesEq H.1 C M U i₀
        J := J'
        cover := largeBlockJEqConn_exactCover H C M U rfl i₀ hMcard hGconn hnoBridge hdeg hEdge
        edgeSet := largeBlockJEq_edgeSet H.1 C M U i₀
        disjoint := largeBlockCoordEdgesEq_disjoint H C M U rfl i₀
        union_eq := largeBlockCoordEdgesEq_iUnion H C M U rfl i₀
        marks_survive := marks_subset_largeBlockJEq H C M U rfl hMcard hGconn hnoBridge hdeg hEdge i₀
        marks_card := hmr
        recover := fun i j hji hj e he => largeBlockJEq_recovers_chain H C M U rfl htwo i₀ i j hji hj
          (by simpa [largeBlockCoordEdgesEq, hj] using he)
        nonempty := largeBlockCoordEdgesEq_nonempty H.1 C M U hEdge i₀ }
    have hj' (i : I) : stampedRank F (J' i).1 = stampedRank F (J (some i)).1 := by
      change stampedRank F (largeBlockJEq H.1 C M U i₀ i) = _
      by_cases hi : i = i₀
      · subst i
        exact largeBlockJEq_self_rank F H C M U rfl i₀ hMcard hGconn hnoBridge hdeg hEdge hTop
      · rw [largeBlockJEq_eq_largeBlockJ_of_ne H.1 C M U i₀ i hi]; rfl
    apply B.toFin (by rw [hdcard]; omega) (by omega) (by omega) F φ ε
    · intro i
      change K ≤ stampedRank F (J' i).1 ∧ stampedRank F (J' i).1 < g
      simpa only [hj' i] using hsomeRange i
    · change _ ≤ ∑ i : I, φ (stampedRank F (J' i).1)
      simp_rw [hj']
      rw [hsome]
      exact equal_slot_mass_lower φ K R g d f ε hε hK hg5 hgR hg5K (by omega)
        hφpos hscale (hEq ▸ hdf) hfd (by omega : 0 < d) hε1 hε2


private noncomputable def classConstant (R : ℕ) : ℝ :=
  ((2 * R + 1 : ℕ) : ℝ) * 2 ^ (3 * R + 1) *
    (Real.exp 1 * ((5 * R + 1).factorial : ℝ) * (3 * R + 1 : ℝ) ^ (5 * R + 1))

private lemma classConstant_pos (R : ℕ) : 0 < classConstant R := by
  unfold classConstant
  positivity

set_option maxHeartbeats 800000 in
private lemma class_product_bound
    {R p : ℕ} (hp : 1 ≤ p) (hpR : p ≤ 3 * R) {D ε v : ℝ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hv : 0 ≤ v)
    (w φ : Fin (p + 1) → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hwφ : ∀ i, w i ≤ Real.exp (-φ i))
    (hSum : ((p : ℝ) + ε) * v ≤ ∑ i, φ i) :
    let m := 2 * R + (p + 1)
    let A : ℝ := ((2 * R + 1) * 2 ^ (p + 1) : ℕ)
    (∏ i, ((A * (Real.exp 1 * (m.factorial : ℝ) * (p : ℝ) ^ m) * (2 + D) ^ m) *
        w i) ^ (1 / (p : ℝ))) ≤
      (classConstant R) ^ 2 * (2 + D) ^ (2 * (5 * R + 1)) *
        Real.exp (-(1 + ε / (3 * (R : ℝ))) * v) := by
  classical
  dsimp
  let m := 2 * R + (p + 1)
  let n := 5 * R + 1
  let A : ℝ := ((2 * R + 1) * 2 ^ (p + 1) : ℕ)
  let B := A * (Real.exp 1 * (m.factorial : ℝ) * (p : ℝ) ^ m) * (2 + D) ^ m
  let C := classConstant R * (2 + D) ^ n
  have hm : m ≤ n := by dsimp [m, n]; omega
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpp : (0 : ℝ) < p := by positivity
  have hR : 0 < R := by omega
  have hRp : (0 : ℝ) < 3 * (R : ℝ) := by positivity
  have hpR' : (p : ℝ) ≤ 3 * (R : ℝ) := by exact_mod_cast hpR
  have hbase : (1 : ℝ) ≤ 2 + D := by linarith
  have hA : A ≤ ((2 * R + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (3 * R + 1) := by
    dsimp [A]
    exact_mod_cast (Nat.mul_le_mul_left (2 * R + 1)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show p + 1 ≤ 3 * R + 1 by omega)))
  have hfact : (m.factorial : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.factorial_le hm
  have hpow : (p : ℝ) ^ m ≤ (3 * (R : ℝ) + 1) ^ n :=
    (pow_le_pow_left₀ hpp.le (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hm)
  have hBC : B ≤ C := by
    dsimp [B, C, classConstant]
    gcongr
  have hB0 : 0 ≤ B := by dsimp [B, A]; positivity
  have hC1 : 1 ≤ C := by
    have hExp : (1 : ℝ) ≤ Real.exp 1 := by simp
    have hFact : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hRone : (1 : ℝ) ≤ 3 * (R : ℝ) + 1 := by linarith
    have hrCast : (1 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * R + 1 by omega)
    change (1 : ℝ) ≤ (((2 * R + 1 : ℕ) : ℝ) * 2 ^ (3 * R + 1) *
      (Real.exp 1 * (n.factorial : ℝ) * (3 * (R : ℝ) + 1) ^ n)) * (2 + D) ^ n
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hrCast (one_le_pow₀ (by norm_num)))
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hExp hFact) (one_le_pow₀ hRone)))
      (one_le_pow₀ hbase)
  have hφ : (1 + ε / (3 * (R : ℝ))) * v ≤ (∑ i, φ i) / (p : ℝ) := by
    have hcoef := div_le_div_of_nonneg_left hε hpp hpR'
    have hmul : (1 + ε / (3 * (R : ℝ))) * v ≤ (1 + ε / p) * v :=
      mul_le_mul_of_nonneg_right (by linarith [hcoef]) hv
    refine hmul.trans ((le_div_iff₀ hpp).mpr ?_)
    convert hSum using 1
    field_simp
  have hnp : ((p : ℝ) + 1) * (1 / p) ≤ 2 := by
    rw [mul_one_div, div_le_iff₀ hpp]
    linarith
  change (∏ i : Fin (p + 1), (B * w i) ^ (1 / (p : ℝ))) ≤ _
  calc
    _ ≤ ∏ i : Fin (p + 1), (C * Real.exp (-φ i)) ^ (1 / (p : ℝ)) := by
      apply real_prod_le_prod
      · exact fun i _ => Real.rpow_nonneg (mul_nonneg hB0 (hw i)) _
      · intro i _
        exact Real.rpow_le_rpow (mul_nonneg hB0 (hw i))
          (mul_le_mul hBC (hwφ i) (hw i) (by linarith)) (by positivity)
    _ = C ^ (((p : ℝ) + 1) * (1 / p)) * Real.exp (-(∑ i, φ i) / p) := by
      simp_rw [Real.mul_rpow (by linarith : 0 ≤ C) (Real.exp_pos _).le,
        ← Real.exp_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ C),
        ← Real.exp_sum, Nat.cast_add, Nat.cast_one]
      congr 2
      · ring
      · rw [← Finset.sum_mul, Finset.sum_neg_distrib]
        ring
    _ ≤ C ^ (2 : ℝ) * Real.exp (-(1 + ε / (3 * (R : ℝ))) * v) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hC1 hnp)
        (Real.exp_le_exp.mpr (by simpa only [neg_div, neg_mul] using neg_le_neg hφ))
        (by positivity) (Real.rpow_nonneg (by linarith) _)
    _ = _ := by
      rw [Real.rpow_two]
      dsimp [C, n]
      rw [mul_pow, ← pow_mul]
      congr 3
      omega


private abbrev BlockClass (R : ℕ) :=
  Σ q : Fin (3 * R + 1), Fin (q.1 + 1) × (Fin (q.1 + 1) → Fin (R + 1))

private noncomputable def largeBlockConstant (R : ℕ) : ℝ :=
  (Fintype.card (BlockClass R) : ℝ) * classConstant R ^ 2

private structure BlockClassMember (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (R K g : ℕ) (φ : ℕ → ℝ) (ε : ℝ) (key : BlockClass R) where
  partition : DeletionPartition H key.1.1 (2 * R) (Fin (key.1.1 + 1)) key.2.1
  hp : 1 ≤ key.1.1
  rank_eq : ∀ i, stampedRank F (partition.J i).1 = (key.2.2 i).1
  rank_range : ∀ i, K ≤ (key.2.2 i).1 ∧ (key.2.2 i).1 < g
  rank_sum : ((key.1.1 : ℝ) + ε) * φ g ≤ ∑ i, φ (key.2.2 i).1

open scoped Classical in
set_option maxHeartbeats 2000000 in
private lemma largeBlock_contribution_uniform
    (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    {lam₀ D : ℝ} (hlam₀ : 0 ≤ lam₀) (hD : 1 ≤ D)
    (hQ : SatisfiesExactCover (penalizedWeight lam₀ W))
    (hcut : 1 / D ≤ lam₀ ∨ ∀ H : ConnStampedSubgraph G S, D < (edgeCount H.1 : ℝ) → W H = 0)
    (R K g : ℕ) (hK : 1 ≤ K) (hg5K : 5 * K ≤ g) (hgR : g ≤ R)
    (φ : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ cubeGap1 g) (hε2 : ε ≤ cubeGap2 g)
    (hφpos : ∀ j, K ≤ j → j ≤ R → 0 < φ j)
    (hscale : ∀ j k, K ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ))
    (hZ : ∀ j, K ≤ j → j < g → rankSum F W j ≤ Real.exp (-φ j)) :
    (∑ H : ConnStampedSubgraph G S, if stampedRank F H.1 = g ∧ ¬ HasSmallBlocks F H g then W H else 0) ≤
      largeBlockConstant R * (2 + D) ^ (2 * (5 * R + 1)) *
        Real.exp (-(1 + ε / (3 * (R : ℝ))) * φ g) := by
  classical
  let T : Finset (ConnStampedSubgraph G S) :=
    Finset.univ.filter fun H => stampedRank F H.1 = g ∧ ¬ HasSmallBlocks F H g
  have chooseClass (H : T) : ∃ key, Nonempty (BlockClassMember F H.1 R K g φ ε key) := by
    have hmem := (Finset.mem_filter.mp H.2).2
    obtain ⟨q, a, B, hp, hrank, hsum⟩ := exists_largeBlockPartition F H.1 hK hg5K hgR
      hmem.1 hmem.2 φ ε hε hε1 hε2 hφpos hscale
    let r : Fin (q.1 + 1) → Fin (R + 1) := fun i =>
      ⟨stampedRank F (B.J i).1, by have hi := (hrank i).2; omega⟩
    exact ⟨⟨q, a, r⟩, ⟨⟨B, hp, fun _ => rfl, hrank, hsum⟩⟩⟩
  let label : T → BlockClass R := fun H => Classical.choose (chooseClass H)
  let member (H : T) : BlockClassMember F H.1 R K g φ ε (label H) :=
    Classical.choice (Classical.choose_spec (chooseClass H))
  let cls (key : BlockClass R) := T.filter fun H => ∃ h : H ∈ T, label ⟨H, h⟩ = key
  have hsum :
      (∑ H : ConnStampedSubgraph G S,
        if stampedRank F H.1 = g ∧ ¬ HasSmallBlocks F H g then W H else 0) =
        ∑ key : BlockClass R, ∑ H ∈ cls key, W H := by
    rw [← Finset.sum_filter]
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset T)) (t := (Finset.univ : Finset (BlockClass R)))
      (g := label) (fun _ _ => Finset.mem_univ _) (fun H : T => W H.1)
    rw [Finset.univ_eq_attach, Finset.sum_attach] at hfiber
    refine hfiber.symm.trans ?_
    apply Finset.sum_congr rfl
    intro key _
    refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨y.2, y.2, (Finset.mem_filter.mp hy).2⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨hT, hkey⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨⟨x, hT⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hkey⟩, rfl⟩
  rw [hsum]
  let δ := ε / (3 * (R : ℝ))
  let fac := classConstant R ^ 2 * (2 + D) ^ (2 * (5 * R + 1))
  have hclass (key : BlockClass R) :
      (∑ H ∈ cls key, W H) ≤ fac * Real.exp (-(1 + δ) * φ g) := by
    by_cases hne : (cls key).Nonempty
    · obtain ⟨q, a, r⟩ := key
      let key : BlockClass R := ⟨q, a, r⟩
      have hmem (H : cls key) : ∃ h : H.1 ∈ T, label ⟨H.1, h⟩ = key :=
        (Finset.mem_filter.mp H.2).2
      let M (H : cls key) : BlockClassMember F H.1 R K g φ ε key :=
        Eq.ndrec (motive := BlockClassMember F H.1 R K g φ ε)
          (member ⟨H.1, Classical.choose (hmem H)⟩) (Classical.choose_spec (hmem H))
      obtain ⟨H, hH⟩ := hne
      let M₀ := M ⟨H, hH⟩
      let B := fun H : cls key => (M H).partition
      have hclassSum := sum_class_le_of_stamped_partitions (cls key) a q.1 (2 * R)
        M₀.hp (by omega : 1 ≤ 2 * R) (Fintype.card_fin _)
        F (fun i => (r i).1)
        (fun H => (B H).marks) (fun H => (B H).X) (fun H => (B H).J)
        (fun H => (B H).cover) (fun H => (B H).edgeSet)
        (fun H i e he => (B H).union_eq ▸ Set.mem_iUnion.mpr ⟨i, he⟩)
        (fun H => (B H).disjoint) (fun H => (B H).union_eq)
        (fun H => (M H).rank_eq) (fun H i => ⟨(B H).marks_survive i, (B H).marks_card⟩)
        (fun H => (B H).recover) (fun H => (B H).nonempty)
        W hW hD hlam₀ hQ hcut
      simp only [Fintype.card_fin, Finset.univ_eq_attach, Finset.sum_attach] at hclassSum
      exact hclassSum.trans (class_product_bound M₀.hp (by have := q.2; omega)
        hD hε (hφpos g (by omega) hgR).le
        (fun i => rankSum F W (r i).1) (fun i => φ (r i).1)
        (fun i => rankSum_nonneg F hW _) (fun i => hZ _ (M₀.rank_range i).1 (M₀.rank_range i).2)
        M₀.rank_sum)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mul_nonneg (by dsimp [fac]; positivity) (Real.exp_pos _).le
  calc
    _ ≤ ∑ _ : BlockClass R, fac * Real.exp (-(1 + δ) * φ g) :=
      Finset.sum_le_sum fun key _ => hclass key
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [fac, largeBlockConstant, δ]
      ring

universe u v

/-- The weighted-graph rank propagation theorem. The same constants work for all
finite ambient graphs, stamp sets and weights at the fixed rank cutoff. -/
theorem rank_propagation_uniform (R : ℕ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ {V : Type u} {S : Type v} [Fintype V] [Fintype S]
        {G : SimpleGraph V} (F : Finset (Sym2 V))
        (W : ConnStampedSubgraph G S → ℝ), (∀ H, 0 ≤ W H) →
      ∀ (K : ℕ), 1 ≤ K → 5 * K ≤ R →
        ∀ (D lam0 : ℝ), 1 ≤ D → 0 ≤ lam0 →
          SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W) →
          (1 / D ≤ lam0 ∨
            ∀ H : ConnStampedSubgraph G S,
              D < (edgeCount (H : StampedSubgraph G S) : ℝ) → W H = 0) →
          ∀ (φ : ℕ → ℝ),
            (∀ j, K ≤ j → j ≤ R → 0 < φ j) →
            (∀ j k, K ≤ j → j ≤ k → k ≤ R → φ j ≤ φ k) →
            (∀ j k, K ≤ j → j ≤ k → k ≤ R →
              φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤
                φ j / (j : ℝ) ^ (1 / 3 : ℝ)) →
            C * Real.log (2 + D) ≤ φ K →
            (∀ j, K ≤ j → j < 5 * K → rankSum F W j ≤ Real.exp (-φ j)) →
            ∀ g, 5 * K ≤ g → g ≤ R →
              rankSum F W g ≤ Real.exp (-(1 + η) * φ g) := by
  classical
  by_cases hR5 : 5 ≤ R
  · obtain ⟨ε, hεpos, hεg⟩ := exists_uniform_cube_gap R hR5
    obtain ⟨Csmall, ηs, hηs, hSabs⟩ := smallBlock_prefactor_absorb R
    let δ : ℝ := ε / (3 * (R : ℝ))
    have hδpos : 0 < δ := by
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      exact div_pos hεpos (by positivity)
    obtain ⟨Clarge, hClarge, hLabs⟩ :=
      exists_absorb_const (largeBlockConstant R) (2 * (5 * R + 1 : ℕ) : ℕ) (δ / 2)
        (by unfold largeBlockConstant; positivity) (by positivity) (half_pos hδpos)
    let η0 : ℝ := min ηs (δ / 2)
    have hη0 : 0 < η0 := lt_min hηs (half_pos hδpos)
    have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    let CsmallAdj : ℝ := Csmall / Real.log 3
    let Ctwo : ℝ := ((2 / η0) * Real.log 2) / Real.log 3
    let C : ℝ := max CsmallAdj (max Clarge Ctwo)
    have hCpos : 0 < C := by
      have hle : Clarge ≤ C :=
        le_trans (le_max_left Clarge Ctwo) (le_max_right CsmallAdj (max Clarge Ctwo))
      exact lt_of_lt_of_le hClarge hle
    refine ⟨C, η0 / 2, hCpos, half_pos hη0, ?_⟩
    intro V S _ _ G F W hW K hK h5KR D lam0 hD hlam0 hQ hcut φ hφpos hφmono hscale hφK hbase g
    induction g using Nat.strong_induction_on with
    | ind g ih =>
      intro hg5K hgR
      have hZ : ∀ j, K ≤ j → j < g → rankSum F W j ≤ Real.exp (-φ j) := by
        intro j hjK hjlt
        by_cases hj5 : j < 5 * K
        · exact hbase j hjK hj5
        · have hstrong := ih j hjlt (by omega) (by omega)
          have hφj : 0 < φ j := hφpos j hjK (by omega)
          have hleexp : Real.exp (-(1 + η0 / 2) * φ j) ≤ Real.exp (-φ j) := by
            apply Real.exp_le_exp.mpr
            nlinarith [hφj, hη0]
          exact le_trans hstrong hleexp
      have hg5 : 5 ≤ g := by omega
      have hε1 : ε ≤ cubeGap1 g := (hεg g hg5 hgR).1
      have hε2 : ε ≤ cubeGap2 g := (hεg g hg5 hgR).2
      have hφg : 0 < φ g := hφpos g (by omega) hgR
      have hφKg : φ K ≤ φ g := hφmono K g le_rfl (by omega) hgR
      have hφbig : C * Real.log (2 + D) ≤ φ g := le_trans hφK hφKg
      have hlogge : Real.log 3 ≤ Real.log (2 + D) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hsmall0 := smallBlock_contribution_le_exp F W hW lam0 hlam0 hQ R K g hK hg5K hgR
        φ hφpos hscale hZ
      have heqexp : -2 * (φ g / (5 : ℝ) ^ (1 / 3 : ℝ)) =
          -(2 / (5 : ℝ) ^ (1 / 3 : ℝ)) * φ g := by ring
      have hsmall1 :
          (∑ H : ConnStampedSubgraph G S, if HasSmallBlocks F H g then W H else 0) ≤
            Real.exp (-(1 + ηs) * φ g) := by
        have hrew : (∑ H : ConnStampedSubgraph G S, if HasSmallBlocks F H g then W H else 0) ≤
            (R : ℝ) ^ 2 * Real.exp (-(2 / (5 : ℝ) ^ (1 / 3 : ℝ)) * φ g) := by
          rw [heqexp] at hsmall0
          exact hsmall0
        have hCsmall : Csmall ≤ φ g := by
          have hAdj : CsmallAdj ≤ C := le_max_left _ _
          have hmul := mul_le_mul hAdj hlogge hlog3pos.le hCpos.le
          have hprod : CsmallAdj * Real.log 3 = Csmall := by
            dsimp [CsmallAdj]
            exact div_mul_cancel₀ Csmall hlog3pos.ne'
          linarith [hφbig, hmul]
        exact le_trans hrew (hSabs (φ g) hCsmall)
      have hsmall : (∑ H : ConnStampedSubgraph G S, if HasSmallBlocks F H g then W H else 0) ≤
          Real.exp (-(1 + η0) * φ g) := by
        refine le_trans hsmall1 (Real.exp_le_exp.mpr ?_)
        have hη : η0 ≤ ηs := min_le_left _ _
        nlinarith [hφg, hη]
      have hlarge_sum := largeBlock_contribution_uniform F W hW hlam0 hD hQ hcut
        R K g hK hg5K hgR φ ε hεpos.le hε1 hε2 hφpos hscale hZ
      have hClog : Clarge * Real.log (2 + D) ≤ φ g := by
        have hle : Clarge ≤ C :=
          le_trans (le_max_left Clarge Ctwo) (le_max_right CsmallAdj (max Clarge Ctwo))
        have hmul := mul_le_mul_of_nonneg_right hle
          (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + D))
        exact le_trans hmul hφbig
      have hNle : largeBlockConstant R * (2 + D) ^ (2 * (5 * R + 1)) ≤
          Real.exp ((δ / 2) * φ g) := by
        simpa only [Real.rpow_natCast] using hLabs D (φ g) hD hClog
      have hlarge :
          (∑ H : ConnStampedSubgraph G S,
            if stampedRank F (H : StampedSubgraph G S) = g ∧ ¬ HasSmallBlocks F H g then W H else 0) ≤
            Real.exp (-(1 + η0) * φ g) := by
        have hstep1 : largeBlockConstant R * (2 + D) ^ (2 * (5 * R + 1)) * Real.exp (-(1 + δ) * φ g) ≤
            Real.exp ((δ / 2) * φ g) * Real.exp (-(1 + δ) * φ g) :=
          mul_le_mul_of_nonneg_right hNle (Real.exp_pos _).le
        have hstep2 : Real.exp ((δ / 2) * φ g) * Real.exp (-(1 + δ) * φ g) =
            Real.exp (-(1 + δ / 2) * φ g) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hstep3 : Real.exp (-(1 + δ / 2) * φ g) ≤ Real.exp (-(1 + η0) * φ g) := by
          apply Real.exp_le_exp.mpr
          have hη : η0 ≤ δ / 2 := min_le_right _ _
          nlinarith [hφg, hη]
        exact le_trans hlarge_sum (le_trans hstep1 (le_trans (le_of_eq hstep2) hstep3))
      have htwo : 2 * Real.exp (-(1 + η0) * φ g) ≤ Real.exp (-(1 + η0 / 2) * φ g) := by
        have hCtwoφ : (2 / η0) * Real.log 2 ≤ φ g := by
          have hCtwo_le : Ctwo ≤ C :=
            le_trans (le_max_right Clarge Ctwo) (le_max_right CsmallAdj (max Clarge Ctwo))
          have hmul := mul_le_mul hCtwo_le hlogge hlog3pos.le hCpos.le
          have hprod : Ctwo * Real.log 3 = (2 / η0) * Real.log 2 := by
            dsimp [Ctwo]
            exact div_mul_cancel₀ ((2 / η0) * Real.log 2) hlog3pos.ne'
          linarith [hφbig, hmul]
        have hlog : Real.log 2 ≤ (η0 / 2) * φ g := by
          have hhalf : 0 ≤ η0 / 2 := (half_pos hη0).le
          have hmul := mul_le_mul_of_nonneg_left hCtwoφ hhalf
          have hleft : (η0 / 2) * ((2 / η0) * Real.log 2) = Real.log 2 := by
            field_simp [hη0.ne']
          rw [hleft] at hmul
          exact hmul
        have h2 : (2 : ℝ) ≤ Real.exp ((η0 / 2) * φ g) := by
          calc
            (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp ((η0 / 2) * φ g) := Real.exp_le_exp.mpr hlog
        calc
          2 * Real.exp (-(1 + η0) * φ g)
              ≤ Real.exp ((η0 / 2) * φ g) * Real.exp (-(1 + η0) * φ g) :=
                mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = Real.exp (-(1 + η0 / 2) * φ g) := by
                rw [← Real.exp_add]
                congr 1
                ring
      rw [rankSum_eq_small_add_large]
      calc
        (∑ H : ConnStampedSubgraph G S, if HasSmallBlocks F H g then W H else 0) +
            (∑ H : ConnStampedSubgraph G S,
              if stampedRank F (H : StampedSubgraph G S) = g ∧ ¬ HasSmallBlocks F H g then
                W H else 0)
            ≤ Real.exp (-(1 + η0) * φ g) + Real.exp (-(1 + η0) * φ g) :=
              add_le_add hsmall hlarge
        _ = 2 * Real.exp (-(1 + η0) * φ g) := by ring
        _ ≤ Real.exp (-(1 + η0 / 2) * φ g) := htwo
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro V S _ _ G F W hW K hK h5KR D lam0 hD hlam0 hQ hcut φ hφpos hφmono hscale hφK hbase g hg5K hgR
    omega

/-- Propagation of weighted-graph rank bounds with the original calling convention.
The constants are supplied by `rank_propagation_uniform`. -/
theorem rank_propagation
    (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H) (R : ℕ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ (K : ℕ), 1 ≤ K → 5 * K ≤ R →
        ∀ (D lam0 : ℝ), 1 ≤ D → 0 ≤ lam0 →
          SatisfiesExactCover (penalizedWeight (G := G) (S := S) lam0 W) →
          (1 / D ≤ lam0 ∨
            ∀ H : ConnStampedSubgraph G S,
              D < (edgeCount (H : StampedSubgraph G S) : ℝ) → W H = 0) →
          ∀ (φ : ℕ → ℝ),
            (∀ j, K ≤ j → j ≤ R → 0 < φ j) →
            (∀ j k, K ≤ j → j ≤ k → k ≤ R → φ j ≤ φ k) →
            (∀ j k, K ≤ j → j ≤ k → k ≤ R →
              φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤
                φ j / (j : ℝ) ^ (1 / 3 : ℝ)) →
            C * Real.log (2 + D) ≤ φ K →
            (∀ j, K ≤ j → j < 5 * K → rankSum F W j ≤ Real.exp (-φ j)) →
            ∀ g, 5 * K ≤ g → g ≤ R →
              rankSum F W g ≤ Real.exp (-(1 + η) * φ g) := by
  clear hF
  obtain ⟨C, η, hC, hη, h⟩ := rank_propagation_uniform R
  exact ⟨C, η, hC, hη, h F W hW⟩

end CoulombR3.Section2

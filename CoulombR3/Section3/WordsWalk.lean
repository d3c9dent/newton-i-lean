import Mathlib
import CoulombR3.Section3.Words

/-!
# Section 3.1 (Part A): Force Walks, Multiplicity, and Measure-Theoretic Summation Rule

Provides the genuine graph-theoretic and measure-theoretic foundation for Section 3.1 (`s:words`,
`Coulomb_R3_readable.tex`, lines 3078–3110):
- `ForceWalk G l`: an `l`-step chronological walk `i₀, i₁, ..., i_l` along edges `e₀, ..., e_{l-1}`
  of `G` with `i_j, i_{j+1} ∈ e_j` (explicitly permitting stays `i_{j+1} = i_j`).
- `ForceWalk.support` & `ForceWalk.support_connected`: the connected subgraph `D ⊆ G` spanned by
  the distinct edges of the walk.
- `ForceWalk.card_walks_with_edges_le`: exact vertex-choice multiplicity
  `Fintype.card {W : ForceWalk G l // W.edges = E} ≤ 2 ^ (l + 1)` (2 choices for `i₀ ∈ e₀` and
  at most 2 choices for each `i_{j+1} ∈ e_j`).
- `orderedSimplex`, `strictOrderedSimplex`, `volume_not_injective_eq_zero`, and
  `lintegral_orderedSimplex_prod`: for any measurable `f : ℝ → ℝ≥0∞` and `s ≥ 0`,
  `(r.factorial : ℝ≥0∞) * ∫⁻ u in orderedSimplex s r, ∏ a, f (u a) = (∫⁻ t in Icc 0 s, f t) ^ r`.
- `walkWeight` (`eq:word`): actual Lebesgue `lintegral` over `orderedSimplex s l` of
  `(∏ j, k (E j) (t j)) * orderedGapProd (List.ofFn t)`.
- `summation_rule_lintegral`: the full Section 3.1 exponential summation rule proved via the
  a.e. disjoint merging bijection `(E, K, t) ↦ (t_kept, t_extra)`, `(eq:lagword)`, Tonelli's
  theorem, `lintegral_orderedSimplex_prod`, and the exponential `tsum` identity.
-/

open MeasureTheory Set SimpleGraph
open scoped BigOperators Classical ENNReal

namespace CoulombR3
namespace Section3

/-! ### Part 1: Force walks, connected support, and vertex multiplicity -/

section ForceWalks

variable {V : Type*} {G : SimpleGraph V}

/-- A chronological force-difference walk of length `l ≥ 1` on a simple graph `G`:
vertices `verts : Fin (l + 1) → V` and edges `edges : Fin l → Sym2 V` such that every step
`edges j` is an edge of `G` containing both `verts j.castSucc` and `verts j.succ`
(allowing stays `verts j.castSucc = verts j.succ`). -/
structure ForceWalk (G : SimpleGraph V) (l : ℕ) where
  verts : Fin (l + 1) → V
  edges : Fin l → Sym2 V
  hmem : ∀ j : Fin l, edges j ∈ G.edgeSet
  hstart : ∀ j : Fin l, verts j.castSucc ∈ edges j
  hend : ∀ j : Fin l, verts j.succ ∈ edges j

/-- The underlying subgraph `D = supp(W)` formed by all edges traversed by `W` and their endpoints. -/
def ForceWalk.support {l : ℕ} (W : ForceWalk G l) : G.Subgraph where
  verts := {v : V | ∃ j : Fin l, v ∈ W.edges j}
  Adj u v := s(u, v) ∈ Set.range W.edges
  adj_sub {u v} h := by
    rcases h with ⟨j, hj⟩
    have hm := W.hmem j
    rw [hj] at hm
    exact hm
  edge_vert {u v} h := by
    rcases h with ⟨j, hj⟩
    exact ⟨j, by rw [hj]; exact Sym2.mem_mk_left u v⟩
  symm := ⟨fun u v h => by
    rcases h with ⟨j, hj⟩
    exact ⟨j, by rw [Sym2.eq_swap]; exact hj⟩⟩

lemma ForceWalk.support_edgeSet {l : ℕ} (W : ForceWalk G l) :
    W.support.edgeSet = Set.range W.edges := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    change W.support.Adj u v ↔ s(u, v) ∈ Set.range W.edges
    rfl

lemma ForceWalk.mem_support_verts_of_vert {l : ℕ} (hl : 0 < l) (W : ForceWalk G l)
    (i : Fin (l + 1)) : W.verts i ∈ W.support.verts := by
  by_cases hi : i.val < l
  · exact ⟨⟨i.val, hi⟩, W.hstart ⟨i.val, hi⟩⟩
  · have heq : i = Fin.last l := Fin.ext (by simp; omega)
    subst heq
    have hpred : l - 1 < l := by omega
    have hsucc : (⟨l - 1, hpred⟩ : Fin l).succ = Fin.last l := Fin.ext (by simp; omega)
    refine ⟨⟨l - 1, hpred⟩, ?_⟩
    rw [← hsucc]
    exact W.hend ⟨l - 1, hpred⟩

/-- Every step edge `W.edges j` connects any two distinct vertices belonging to it in `W.support`. -/
lemma ForceWalk.support_reachable_of_mem_edge {l : ℕ} (W : ForceWalk G l) (j : Fin l)
    {u v : V} (hu : u ∈ W.edges j) (hv : v ∈ W.edges j) :
    W.support.coe.Reachable ⟨u, ⟨j, hu⟩⟩ ⟨v, ⟨j, hv⟩⟩ := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · have hpair : W.edges j = s(u, v) := by
      cases h : W.edges j using Sym2.ind with
      | _ a b =>
        rw [h, Sym2.mem_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl huv
    refine SimpleGraph.Adj.reachable ?_
    change W.support.Adj u v
    exact ⟨j, hpair⟩

/-- The support of any nonempty force walk (`l ≥ 1`) is connected. -/
theorem ForceWalk.support_connected {l : ℕ} (hl : 0 < l) (W : ForceWalk G l) :
    W.support.Connected := by
  -- First show every `W.verts i` is reachable from `W.verts 0`
  have hwalk_reach : ∀ (k : ℕ) (hk : k ≤ l),
      W.support.coe.Reachable
        ⟨W.verts 0, W.mem_support_verts_of_vert hl 0⟩
        ⟨W.verts ⟨k, Nat.lt_succ_of_le hk⟩,
          W.mem_support_verts_of_vert hl ⟨k, Nat.lt_succ_of_le hk⟩⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk_lt : k < l := hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hstep : W.support.coe.Reachable
          ⟨W.verts ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩,
            W.mem_support_verts_of_vert hl _⟩
          ⟨W.verts ⟨k + 1, Nat.lt_succ_of_le hk⟩,
            W.mem_support_verts_of_vert hl _⟩ :=
        W.support_reachable_of_mem_edge ⟨k, hk_lt⟩ (W.hstart ⟨k, hk_lt⟩) (W.hend ⟨k, hk_lt⟩)
      exact hprev.trans hstep
  have hpre : W.support.coe.Preconnected := by
    intro x y
    rcases x with ⟨u, ⟨j₁, hu⟩⟩
    rcases y with ⟨v, ⟨j₂, hv⟩⟩
    have h1 : W.support.coe.Reachable
        ⟨W.verts 0, W.mem_support_verts_of_vert hl 0⟩ ⟨u, ⟨j₁, hu⟩⟩ :=
      (hwalk_reach j₁.val (Nat.le_of_lt j₁.isLt)).trans
        (W.support_reachable_of_mem_edge j₁ (W.hstart j₁) hu)
    have h2 : W.support.coe.Reachable
        ⟨W.verts 0, W.mem_support_verts_of_vert hl 0⟩ ⟨v, ⟨j₂, hv⟩⟩ :=
      (hwalk_reach j₂.val (Nat.le_of_lt j₂.isLt)).trans
        (W.support_reachable_of_mem_edge j₂ (W.hstart j₂) hv)
    exact h1.symm.trans h2
  have : Nonempty W.support.verts := ⟨⟨W.verts 0, W.mem_support_verts_of_vert hl 0⟩⟩
  exact ⟨⟨hpre⟩⟩

/-- Finite type instance on `ForceWalk G l` when `V` is finite. -/
noncomputable instance instFintypeForceWalk [Fintype V] {G : SimpleGraph V} {l : ℕ} :
    Fintype (ForceWalk G l) := by
  refine Fintype.ofInjective (fun W : ForceWalk G l => (W.verts, W.edges)) ?_
  intro W₁ W₂ hEq
  cases W₁; cases W₂
  simp only [Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  rfl

/-- A `Sym2 V` has at most 2 elements. -/
lemma card_sym2_toFinset_le_two [DecidableEq V] (e : Sym2 V) :
    e.toFinset.card ≤ 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.toFinset_mk_eq]
    exact Finset.card_le_two

/-- Exact vertex-choice multiplicity of Section 3.1:
given a fixed edge sequence `E : Fin l → Sym2 V` (`l ≥ 1`), there are at most `2 ^ (l + 1)`
distinct force walks `W : ForceWalk G l` with `W.edges = E` (at most 2 choices for `i₀ ∈ E 0`,
and at most 2 choices for each `i_{j+1} ∈ E j`). -/
theorem ForceWalk.card_walks_with_edges_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l : ℕ} (hl : 0 < l) (E : Fin l → Sym2 V) :
    Fintype.card {W : ForceWalk G l // W.edges = E} ≤ 2 ^ (l + 1) := by
  let slot : Fin (l + 1) → Finset V := fun i =>
    if h : i.val = 0 then (E ⟨0, hl⟩).toFinset
    else (E ⟨i.val - 1, by omega⟩).toFinset
  let toChoice : {W : ForceWalk G l // W.edges = E} → ∀ i : Fin (l + 1), {v : V // v ∈ slot i} :=
    fun ⟨W, hW⟩ i => ⟨W.verts i, by
      dsimp only [slot]
      split_ifs with h0
      · have hi0 : i = (⟨0, hl⟩ : Fin l).castSucc := Fin.ext h0
        rw [hi0, Sym2.mem_toFinset, ← hW]
        exact W.hstart ⟨0, hl⟩
      · have hisucc : i = (⟨i.val - 1, by omega⟩ : Fin l).succ := Fin.ext (by simp; omega)
        rw [hisucc, Sym2.mem_toFinset, ← hW]
        exact W.hend ⟨i.val - 1, by omega⟩⟩
  have hinj : Function.Injective toChoice := by
    rintro ⟨⟨v₁, e₁, hm₁, hs₁, he₁⟩, hW₁⟩ ⟨⟨v₂, e₂, hm₂, hs₂, he₂⟩, hW₂⟩ hEq
    dsimp only at hW₁ hW₂
    subst hW₁; subst hW₂
    have hv : v₁ = v₂ := by
      funext i
      exact congrArg Subtype.val (congrFun hEq i)
    subst hv
    rfl
  calc Fintype.card {W : ForceWalk G l // W.edges = E}
      ≤ Fintype.card (∀ i : Fin (l + 1), {v : V // v ∈ slot i}) :=
        Fintype.card_le_of_injective toChoice hinj
    _ = ∏ i : Fin (l + 1), Fintype.card {v : V // v ∈ slot i} := Fintype.card_pi
    _ = ∏ i : Fin (l + 1), (slot i).card := by
        refine Finset.prod_congr rfl fun i _ => Fintype.card_coe (slot i)
    _ ≤ ∏ _i : Fin (l + 1), 2 := by
        refine Finset.prod_le_prod fun i _ => ?_
        dsimp only [slot]
        split_ifs <;> exact card_sym2_toFinset_le_two _
    _ = 2 ^ (l + 1) := by simp

end ForceWalks

/-! ### Part 2: Measure-theoretic lemmas on `ℝ^ι` and the ordered simplex -/

section SimplexMeasures

/-- The `r`-dimensional closed ordered time simplex `{0 ≤ u₀ ≤ ... ≤ u_{r-1} ≤ s}`. -/
def orderedSimplex (s : ℝ) (r : ℕ) : Set (Fin r → ℝ) :=
  {u | (∀ a : Fin r, u a ∈ Set.Icc 0 s) ∧ Monotone u}

/-- The `r`-dimensional strict ordered time simplex `{0 ≤ u₀ < ... < u_{r-1} ≤ s}`. -/
def strictOrderedSimplex (s : ℝ) (r : ℕ) : Set (Fin r → ℝ) :=
  {u | (∀ a : Fin r, u a ∈ Set.Icc 0 s) ∧ StrictMono u}

lemma orderedSimplex_measurableSet (s : ℝ) (r : ℕ) :
    MeasurableSet (orderedSimplex s r) := by
  have h1 : MeasurableSet {u : Fin r → ℝ | ∀ a : Fin r, u a ∈ Set.Icc 0 s} := by
    have : {u : Fin r → ℝ | ∀ a : Fin r, u a ∈ Set.Icc 0 s} =
        ⋂ a : Fin r, (fun u : Fin r → ℝ => u a) ⁻¹' Set.Icc 0 s := by ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun a => measurableSet_Icc.preimage (measurable_pi_apply a)
  have h2 : MeasurableSet {u : Fin r → ℝ | Monotone u} := by
    have : {u : Fin r → ℝ | Monotone u} =
        ⋂ a : Fin r, ⋂ b : Fin r, ⋂ (_ : a ≤ b), {u : Fin r → ℝ | u a ≤ u b} := by
      ext u; simp [Monotone]
    rw [this]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (measurable_pi_apply a) (measurable_pi_apply b)
  exact h1.inter h2

lemma strictOrderedSimplex_measurableSet (s : ℝ) (r : ℕ) :
    MeasurableSet (strictOrderedSimplex s r) := by
  have h1 : MeasurableSet {u : Fin r → ℝ | ∀ a : Fin r, u a ∈ Set.Icc 0 s} := by
    have : {u : Fin r → ℝ | ∀ a : Fin r, u a ∈ Set.Icc 0 s} =
        ⋂ a : Fin r, (fun u : Fin r → ℝ => u a) ⁻¹' Set.Icc 0 s := by ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun a => measurableSet_Icc.preimage (measurable_pi_apply a)
  have h2 : MeasurableSet {u : Fin r → ℝ | StrictMono u} := by
    have : {u : Fin r → ℝ | StrictMono u} =
        ⋂ a : Fin r, ⋂ b : Fin r, ⋂ (_ : a < b), {u : Fin r → ℝ | u a < u b} := by
      ext u; simp [StrictMono]
    rw [this]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  exact h1.inter h2

/-- Product Lebesgue integral of a product of 1-variable measurable functions on `ℝ^ι`. -/
theorem lintegral_pi_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ι → ℝ, ∏ i : ι, f i (x i)) = ∏ i : ι, ∫⁻ y : ℝ, f i y := by
  -- Reduce to `Fin n` via `Fintype.equivFin ι`
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e
  have hlhs : (∫⁻ x : ι → ℝ, ∏ i : ι, f i (x i)) =
      ∫⁻ y : Fin (Fintype.card ι) → ℝ, ∏ j : Fin (Fintype.card ι), f (e.symm j) (y j) := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft _ e).measurableEmbedding]
    congr 1; ext x
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [MeasurableEquiv.piCongrLeft]
  rw [hlhs]
  suffices hfin : ∀ (n : ℕ) (g : Fin n → ℝ → ℝ≥0∞), (∀ j, Measurable (g j)) →
      (∫⁻ y : Fin n → ℝ, ∏ j : Fin n, g j (y j)) = ∏ j : Fin n, ∫⁻ t : ℝ, g j t by
    rw [hfin (Fintype.card ι) (fun j => f (e.symm j)) (fun j => hf (e.symm j))]
    exact e.symm.prod_comp (fun i => ∫⁻ y : ℝ, f i y)
  intro n
  induction n with
  | zero =>
    intro g _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, MeasureTheory.lintegral_const, one_mul]
    change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]
    simp
  | succ n ih =>
    intro g hg
    have hmp0 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    calc (∫⁻ y : Fin (n + 1) → ℝ, ∏ j : Fin (n + 1), g j (y j))
        = ∫⁻ y : Fin (n + 1) → ℝ,
            (fun p : ℝ × (Fin n → ℝ) => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j))
              (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 y) := by
          congr 1; ext y
          rw [Fin.prod_univ_succ]
          rfl
      _ = ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) :=
          hmp0.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding
            (fun p : ℝ × (Fin n → ℝ) => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j))
      _ = (∫⁻ t : ℝ, g 0 t) * (∫⁻ y : Fin n → ℝ, ∏ j : Fin n, g j.succ (y j)) := by
          have hmeas2 : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, g j.succ (y j)) :=
            Finset.measurable_prod Finset.univ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
          rw [Measure.volume_eq_prod,
            MeasureTheory.lintegral_prod_mul (hg 0).aemeasurable hmeas2.aemeasurable]
      _ = (∫⁻ t : ℝ, g 0 t) * (∏ j : Fin n, ∫⁻ t : ℝ, g j.succ t) := by
          rw [ih (fun j => g j.succ) (fun j => hg j.succ)]
      _ = ∏ j : Fin (n + 1), ∫⁻ t : ℝ, g j t :=
          (Fin.prod_univ_succ (fun j : Fin (n + 1) => ∫⁻ t : ℝ, g j t)).symm

/-- A diagonal hyperplane `{x : ι → ℝ | x i = x j}` for `i ≠ j` has Lebesgue measure zero. -/
theorem volume_coord_eq_zero {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) :
    (volume : Measure (ι → ℝ)) {x : ι → ℝ | x i = x j} = 0 := by
  let e : ι ≃ Option {k : ι // k ≠ i} :=
    { toFun := fun k => if h : k = i then none else some ⟨k, h⟩
      invFun := fun o => Option.elim o i Subtype.val
      left_inv := fun k => by by_cases h : k = i <;> simp [h]
      right_inv := fun o => by cases o with | none => simp | some k => simp [k.2] }
  let e' : Option {k : ι // k ≠ i} ≃ Fin (Fintype.card {k : ι // k ≠ i} + 1) :=
    (Equiv.optionCongr (Fintype.equivFin {k : ι // k ≠ i})).trans (finSuccEquiv' 0).symm
  -- Even simpler: map `{k | k = i}` to `0 : Fin (n + 1)` via `piFinSuccAbove`!
  let n := Fintype.card {k : ι // k ≠ i}
  let eFin : ι ≃ Fin (n + 1) := e.trans e'
  have hi0 : eFin i = 0 := by
    simp [eFin, e, e']
  have hjne : eFin j ≠ 0 := by
    rw [← hi0]
    exact fun h => hij (eFin.injective h.symm)
  obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero hjne
  have hmp1 := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => ℝ) eFin
  have hmp2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp := hmp2.comp hmp1
  let S : Set (ℝ × (Fin n → ℝ)) := {p | p.1 = p.2 j'}
  have hS_meas : MeasurableSet S := measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 ∘ MeasurableEquiv.piCongrLeft (fun _ => ℝ) eFin) ⁻¹' S =
      {x : ι → ℝ | x i = x j} := by
    ext x
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, S]
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) eFin x) 0 =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) eFin x) j'.succ ↔ x i = x j
    rw [← hi0, ← hj']
    simp [MeasurableEquiv.piCongrLeft]
  rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.volume_eq_prod]
  rw [Measure.prod_apply_symm hS_meas]
  have hslice : ∀ y : Fin n → ℝ, (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' S) = 0 := by
    intro y
    have : (fun x => (x, y)) ⁻¹' S = {y j'} := by ext t; simp [S]
    rw [this, Real.volume_singleton]
  simp [hslice]

/-- The set of non-injective tuples `{x : ι → ℝ | ¬ Function.Injective x}` has Lebesgue measure zero. -/
theorem volume_not_injective_eq_zero {ι : Type*} [Fintype ι] :
    (volume : Measure (ι → ℝ)) {x : ι → ℝ | ¬ Function.Injective x} = 0 := by
  have hsub : {x : ι → ℝ | ¬ Function.Injective x} ⊆
      ⋃ i : ι, ⋃ j : ι, ⋃ (_ : i ≠ j), {x : ι → ℝ | x i = x j} := by
    intro x hx
    rw [Set.mem_ofPred_eq, Function.Injective] at hx
    push Not at hx
    rcases hx with ⟨i, j, heq, hne⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, heq⟩⟩⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
  exact volume_coord_eq_zero hij

/-- Any strictly monotone tuple is equal to another strictly monotone reindexing only for the
identity permutation. -/
lemma strictMono_comp_perm_eq_refl {r : ℕ} {u v : Fin r → ℝ} {σ : Equiv.Perm (Fin r)}
    (hu : StrictMono u) (hv : StrictMono v) (h : u = v ∘ σ) :
    σ = Equiv.refl (Fin r) := by
  ext a
  -- Since `v ∘ σ = u` is `StrictMono` and `v` is `StrictMono`, `σ` is `StrictMono`
  have hσ_mono : StrictMono σ := fun i j hij => hv.lt_iff_lt.mp (by simpa [h] using hu hij)
  -- A strictly monotone map `Fin r → Fin r` is the identity!
  have hid : ∀ k (hk : k < r), (σ ⟨k, hk⟩).val = k := by
    intro k
    induction k with
    | zero =>
      intro hk
      by_contra hne
      have hpos : 0 < (σ ⟨0, hk⟩).val := Nat.pos_of_ne_zero hne
      -- Every element is ≥ `σ 0 > 0`, so `0` is not in the range of `σ`!
      have h0 : ∃ b : Fin r, σ b = ⟨0, hk⟩ := σ.surjective ⟨0, hk⟩
      rcases h0 with ⟨b, hb⟩
      have hge : (σ ⟨0, hk⟩).val ≤ (σ b).val := by
        rcases eq_or_lt_of_le (Nat.zero_le b.val) with h0b | hlt
        · have : b = ⟨0, hk⟩ := Fin.ext h0b.symm; rw [this]
        · exact le_of_lt (hσ_mono hlt)
      rw [hb] at hge
      have hge' : (σ ⟨0, hk⟩).val ≤ 0 := hge
      omega
    | succ k ih =>
      intro hk
      have hk0 : k < r := Nat.lt_of_succ_lt hk
      have ihk := ih hk0
      have hgt : k < (σ ⟨k + 1, hk⟩).val := by
        have hlt := hσ_mono (show (⟨k, hk0⟩ : Fin r) < ⟨k + 1, hk⟩ by exact Nat.lt_succ_self k)
        change (σ ⟨k, hk0⟩).val < (σ ⟨k + 1, hk⟩).val at hlt
        omega
      by_contra hne
      have hge2 : k + 2 ≤ (σ ⟨k + 1, hk⟩).val := by omega
      obtain ⟨b, hb⟩ := σ.surjective ⟨k + 1, hk⟩
      have hb_le : b.val ≤ k := by
        by_contra hgt_b
        have hge_b : k + 1 ≤ b.val := by omega
        rcases eq_or_lt_of_le hge_b with heq_b | hlt_b
        · have : b = ⟨k + 1, hk⟩ := Fin.ext heq_b.symm
          rw [this] at hb
          have hv : (σ ⟨k + 1, hk⟩).val = k + 1 := congrArg Fin.val hb
          omega
        · have hlt := hσ_mono (show (⟨k + 1, hk⟩ : Fin r) < b from hlt_b)
          change (σ ⟨k + 1, hk⟩).val < (σ b).val at hlt
          rw [hb] at hlt
          have hlt' : (σ ⟨k + 1, hk⟩).val < k + 1 := hlt
          omega
      have hle_val : (σ b).val ≤ k := by
        rcases eq_or_lt_of_le hb_le with heq_b | hlt_b
        · have : b = ⟨k, hk0⟩ := Fin.ext heq_b
          rw [this]; exact le_of_eq ihk
        · have hlt := hσ_mono (show b < ⟨k, hk0⟩ from hlt_b)
          change (σ b).val < (σ ⟨k, hk0⟩).val at hlt
          omega
      rw [hb] at hle_val
      have hle' : k + 1 ≤ k := hle_val
      omega
  exact hid a.val a.isLt

/-- **Simplex Factorial Formula** (Section 3.1):
For any measurable `f : ℝ → ℝ≥0∞` and `s : ℝ`, `r : ℕ`,
`(r.factorial : ℝ≥0∞) * ∫⁻ u in orderedSimplex s r, ∏ a : Fin r, f (u a) = (∫⁻ t in Set.Icc 0 s, f t) ^ r`. -/
theorem lintegral_orderedSimplex_prod (f : ℝ → ℝ≥0∞) (hf : Measurable f) (s : ℝ) (r : ℕ) :
    (r.factorial : ℝ≥0∞) * ∫⁻ u in orderedSimplex s r, ∏ a : Fin r, f (u a) =
      (∫⁻ t in Set.Icc 0 s, f t) ^ r := by
  -- Step 1: `orderedSimplex s r` and `strictOrderedSimplex s r` agree a.e.
  have hsub_ae : orderedSimplex s r \ strictOrderedSimplex s r ⊆
      {u : Fin r → ℝ | ¬ Function.Injective u} := by
    intro u ⟨⟨hIcc, hmono⟩, hnot⟩ hinj
    apply hnot
    refine ⟨hIcc, fun a b hab => ?_⟩
    exact lt_of_le_of_ne (hmono (le_of_lt hab)) (fun h => ne_of_lt hab (hinj h))
  have hae_eq : (orderedSimplex s r : Set (Fin r → ℝ)) =ᵐ[volume] strictOrderedSimplex s r := by
    refine MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null hsub_ae volume_not_injective_eq_zero, ?_⟩
    have : strictOrderedSimplex s r \ orderedSimplex s r = ∅ := by
      ext u
      simp only [Set.mem_sdiff, strictOrderedSimplex, orderedSimplex, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun ⟨h1, h2⟩ h => h h1 h2.monotone
    rw [this, measure_empty]
  rw [MeasureTheory.setLIntegral_congr hae_eq]
  -- Step 2: Partition `{u ∈ [0, s]^r | Function.Injective u}` by permutations `σ : Equiv.Perm (Fin r)`
  let box : Set (Fin r → ℝ) := {u | ∀ a : Fin r, u a ∈ Set.Icc 0 s}
  let boxInj : Set (Fin r → ℝ) := box ∩ {u | Function.Injective u}
  let piece : Equiv.Perm (Fin r) → Set (Fin r → ℝ) :=
    fun σ => (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) σ) ⁻¹' strictOrderedSimplex s r
  have hpiece_meas : ∀ σ, MeasurableSet (piece σ) := fun σ =>
    (strictOrderedSimplex_measurableSet s r).preimage (MeasurableEquiv.piCongrLeft _ σ).measurable
  have hpi_eq : ∀ (σ : Equiv.Perm (Fin r)) (u : Fin r → ℝ),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) σ u) = u ∘ σ.symm := by
    intro σ u; ext a
    change Equiv.piCongrLeft (fun _ : Fin r => ℝ) σ u a = u (σ.symm a)
    simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin r => ℝ) σ u (σ.symm a)
  have hpiece_eq : ∀ σ, piece σ = {u | (∀ a, u a ∈ Set.Icc 0 s) ∧ StrictMono (u ∘ σ.symm)} := by
    intro σ
    ext u
    simp only [piece, Set.mem_preimage, hpi_eq, strictOrderedSimplex, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun a => by simpa using h1 (σ a), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun a => h1 (σ.symm a), h2⟩
  have hdisj : Pairwise (Function.onFun Disjoint piece) := by
    intro σ₁ σ₂ hne
    change Disjoint (piece σ₁) (piece σ₂)
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    rw [hpiece_eq] at hu₁ hu₂
    have hcomp : u ∘ σ₁.symm = (u ∘ σ₂.symm) ∘ (σ₁.symm.trans σ₂) := by
      ext a; simp
    have hrefl := strictMono_comp_perm_eq_refl hu₁.2 hu₂.2 hcomp
    apply hne
    ext a
    have hfa := Equiv.congr_fun hrefl (σ₁ a)
    have hfeq : σ₂ a = σ₁ a := by simpa [Equiv.trans_apply] using hfa
    exact congrArg Fin.val hfeq.symm
  have hunion : (⋃ σ : Equiv.Perm (Fin r), piece σ) = boxInj := by
    ext u
    simp only [Set.mem_iUnion, boxInj, box, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hσ⟩
      rw [hpiece_eq] at hσ
      refine ⟨hσ.1, fun a b hab => ?_⟩
      have h1 : (u ∘ σ.symm) (σ a) = (u ∘ σ.symm) (σ b) := by simpa using hab
      exact σ.injective (hσ.2.injective h1)
    · rintro ⟨hIcc, hinj⟩
      let σ : Equiv.Perm (Fin r) := (Tuple.sort u).symm
      refine ⟨σ, ?_⟩
      rw [hpiece_eq]
      refine ⟨hIcc, fun a b hab => ?_⟩
      have hmono : Monotone (u ∘ Tuple.sort u) := Tuple.monotone_sort u
      have hle : (u ∘ σ.symm) a ≤ (u ∘ σ.symm) b := by
        simpa [σ] using hmono (le_of_lt hab)
      exact lt_of_le_of_ne hle (fun heq => ne_of_lt hab (σ.symm.injective (hinj heq)))
  -- Step 3: Each piece has the same integral as `strictOrderedSimplex s r`
  have hpiece_int : ∀ σ : Equiv.Perm (Fin r),
      (∫⁻ u in piece σ, ∏ a : Fin r, f (u a)) =
        ∫⁻ u in strictOrderedSimplex s r, ∏ a : Fin r, f (u a) := by
    intro σ
    have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) σ
    let g : (Fin r → ℝ) → ℝ≥0∞ := fun u => ∏ a : Fin r, f (u a)
    have hinv : ∀ u : Fin r → ℝ, g (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ u) = g u := by
      intro u
      simp only [g, hpi_eq, Function.comp_apply]
      exact Equiv.prod_comp σ.symm (fun a => f (u a))
    calc (∫⁻ u in piece σ, g u)
        = ∫⁻ u in MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ ⁻¹' strictOrderedSimplex s r,
            g (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ u) := by
          refine MeasureTheory.setLIntegral_congr_fun (hpiece_meas σ) fun u _ => (hinv u).symm
      _ = ∫⁻ v in strictOrderedSimplex s r, g v := by
          exact hmp.setLIntegral_comp_preimage_emb
            (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ).measurableEmbedding g
            (strictOrderedSimplex s r)
  -- Step 4: Sum over `σ : Equiv.Perm (Fin r)` and compute the cube integral via `lintegral_pi_prod`
  have hbox_ae : (box : Set (Fin r → ℝ)) =ᵐ[volume] boxInj := by
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (t := {u : Fin r → ℝ | ¬ Function.Injective u}) ?_
        volume_not_injective_eq_zero
      intro u hu hinj
      exact hu.2 ⟨hu.1, hinj⟩
    · have : boxInj \ box = ∅ := by ext u; simp [boxInj]; tauto
      rw [this, measure_empty]
  have hsum : (r.factorial : ℝ≥0∞) * ∫⁻ u in strictOrderedSimplex s r, ∏ a : Fin r, f (u a) =
      ∫⁻ u in box, ∏ a : Fin r, f (u a) := by
    rw [MeasureTheory.setLIntegral_congr hbox_ae, ← hunion,
      MeasureTheory.lintegral_iUnion hpiece_meas hdisj]
    simp_rw [hpiece_int]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum]
  -- Evaluate `∫⁻ u in box, ∏ a, f (u a)` via `lintegral_pi_prod`
  have hbox_meas : MeasurableSet box := by
    have : box = ⋂ a : Fin r, (fun u : Fin r → ℝ => u a) ⁻¹' Set.Icc 0 s := by ext u; simp [box]
    rw [this]
    exact MeasurableSet.iInter fun a => measurableSet_Icc.preimage (measurable_pi_apply a)
  rw [← MeasureTheory.lintegral_indicator hbox_meas]
  have hind : box.indicator (fun u : Fin r → ℝ => ∏ a : Fin r, f (u a)) =
      fun u : Fin r → ℝ => ∏ a : Fin r, (Set.Icc 0 s).indicator f (u a) := by
    ext u
    by_cases hu : u ∈ box
    · rw [Set.indicator_of_mem hu]
      refine Finset.prod_congr rfl fun a _ => (Set.indicator_of_mem (hu a) f).symm
    · rw [Set.indicator_of_notMem hu]
      simp only [box, Set.mem_ofPred_eq, not_forall] at hu
      rcases hu with ⟨a₀, ha₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (Set.indicator_of_notMem ha₀ f)
  rw [hind, lintegral_pi_prod (fun _ => (Set.Icc 0 s).indicator f) (fun _ => hf.indicator measurableSet_Icc)]
  simp_rw [MeasureTheory.lintegral_indicator measurableSet_Icc]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end SimplexMeasures

/-! ### Part 3: Chronological walk weight `(eq:word)` and the Summation Rule -/

section SummationRule

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: two strictly increasing lists with the same membership are equal. -/
private lemma list_eq_of_pairwise_lt_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons a as ih =>
    intro l₂ h1 h2 hmem
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (List.not_mem_nil)
    | cons b bs =>
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · have hlt1 : a < b := (List.pairwise_cons.mp h1).1 b hb_as
            have hlt2 : b < a := (List.pairwise_cons.mp h2).1 a ha_bs
            exact absurd (lt_trans hlt1 hlt2) (lt_irrefl a)
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 fun x => ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h1).1 x hxa)
        exact (hx.mp (Or.inr hxa)).resolve_left hne
      · intro hxb
        have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h2).1 x hxb)
        exact (hx.mpr (Or.inr hxb)).resolve_left hne

/-- Helper: finite-union subadditivity for `lintegral`. -/
private lemma lintegral_biUnion_finset_le' {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ) ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (MeasureTheory.lintegral_union_le f (t a) _).trans (add_le_add le_rfl ih)

/-- Helper: factoring an infinite `ℝ≥0∞`-sum over `ι → ℕ` of a finite product into a product
of 1D infinite sums. -/
theorem ennreal_tsum_pi_prod {ι : Type*} [Fintype ι] (g : ι → ℕ → ℝ≥0∞) :
    (∑' r : ι → ℕ, ∏ i : ι, g i (r i)) = ∏ i : ι, ∑' k : ℕ, g i k := by
  let eFin := Fintype.equivFin ι
  have hreidx : (∑' r : ι → ℕ, ∏ i : ι, g i (r i)) =
      ∑' r : Fin (Fintype.card ι) → ℕ, ∏ j : Fin (Fintype.card ι), g (eFin.symm j) (r j) := by
    rw [← Equiv.tsum_eq (Equiv.piCongrLeft (fun _ => ℕ) eFin)]
    congr 1; funext r
    rw [← eFin.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hval : Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℕ) eFin r (eFin i) = r i := by
      simp
    rw [hval, Equiv.symm_apply_apply]
  rw [hreidx]
  suffices hfin : ∀ (n : ℕ) (h : Fin n → ℕ → ℝ≥0∞),
      (∑' r : Fin n → ℕ, ∏ j : Fin n, h j (r j)) = ∏ j : Fin n, ∑' k : ℕ, h j k by
    rw [hfin (Fintype.card ι) (fun j => g (eFin.symm j))]
    exact eFin.symm.prod_comp (fun i => ∑' k : ℕ, g i k)
  intro n
  induction n with
  | zero =>
    intro h
    rw [tsum_fintype]
    simp
  | succ n ih =>
    intro h
    let e0 : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    rw [← Equiv.tsum_eq e0]
    have hprod_eq : ∀ p : ℕ × (Fin n → ℕ),
        (∏ j : Fin (n + 1), h j (e0 p j)) = h 0 p.1 * ∏ j : Fin n, h j.succ (p.2 j) := by
      intro ⟨a, rest⟩
      rw [Fin.prod_univ_succ]
      simp [e0]
    simp_rw [hprod_eq]
    rw [tsum_prod', Fin.prod_univ_succ]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => h j.succ)]
    rw [ENNReal.tsum_mul_right]

/-- The chronological integral weight `(eq:word)` of an edge sequence `E : Fin l → Sym2 V` on `[0, s]`:
`∫⁻ t in orderedSimplex s l, (∏ j, k (E j) (t j)) * ofReal (orderedGapProd (List.ofFn t))`. -/
noncomputable def edgeWordWeight (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) {l : ℕ}
    (E : Fin l → Sym2 V) : ℝ≥0∞ :=
  ∫⁻ t in orderedSimplex s l,
    (∏ j : Fin l, k (E j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t))

/-- The first-moment `m_e = ∫⁻_{t ∈ [0, s]} |t - τ e| * k e t` of kernel `k e` about centre `τ e`. -/
noncomputable def edgeMoment (k : Sym2 V → ℝ → ℝ≥0∞) (τ : Sym2 V → ℝ) (s : ℝ) (e : Sym2 V) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc 0 s, ENNReal.ofReal |t - τ e| * k e t

/-- For a kept-time assignment `t : D → ℝ` on a nonempty finite edge set `D`, the product of
successive gaps after sorting the `n = |D|` kept times in increasing order. -/
noncomputable def sortedKeptGapProd (D : Finset (Sym2 V)) (t : D → ℝ) : ℝ :=
  let eFin : Fin D.card ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let vals : Fin D.card → ℝ := fun i => t (eFin i)
  orderedGapProd (List.ofFn (vals ∘ Tuple.sort vals))

omit [Fintype V] [DecidableEq V] in
lemma sortedKeptGapProd_eq_of_strictMono {D : Finset (Sym2 V)} {t : D → ℝ}
    {σ : Fin D.card ≃ D} (hσ : StrictMono (t ∘ σ)) :
    sortedKeptGapProd D t = orderedGapProd (List.ofFn (t ∘ σ)) := by
  unfold sortedKeptGapProd
  set eFin : Fin D.card ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  set vals : Fin D.card → ℝ := fun i => t (eFin i)
  have hinj : Function.Injective vals := by
    intro a b hab
    have h1 : (t ∘ σ) (σ.symm (eFin a)) = (t ∘ σ) (σ.symm (eFin b)) := by simpa [vals] using hab
    exact eFin.injective (σ.symm.injective (hσ.injective h1))
  have hsort_strict : StrictMono (vals ∘ Tuple.sort vals) := fun a b hab => by
    have hle := Tuple.monotone_sort vals (le_of_lt hab)
    exact lt_of_le_of_ne hle fun heq => ne_of_lt hab ((Tuple.sort vals).injective (hinj heq))
  let π : Equiv.Perm (Fin D.card) := (Tuple.sort vals).trans (eFin.trans σ.symm)
  have hcomp : vals ∘ Tuple.sort vals = (t ∘ σ) ∘ π := by
    ext a
    simp [π, vals]
  have hpi := strictMono_comp_perm_eq_refl hsort_strict hσ hcomp
  have heq_fn : vals ∘ Tuple.sort vals = t ∘ σ := by
    rw [hcomp, hpi]; rfl
  change orderedGapProd (List.ofFn (vals ∘ Tuple.sort vals)) = orderedGapProd (List.ofFn (t ∘ σ))
  rw [heq_fn]

omit [Fintype V] [DecidableEq V] in
/-- Measurability of `sortedKeptGapProd D : (D → ℝ) → ℝ` (using order-statistic measurability). -/
lemma measurable_sortedKeptGapProd (D : Finset (Sym2 V)) :
    Measurable (sortedKeptGapProd D) := by
  unfold sortedKeptGapProd
  set eFin : Fin D.card ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  have hgap_meas : ∀ n, Measurable (fun v : Fin n → ℝ => orderedGapProd (List.ofFn v)) := by
    intro n
    induction n with
    | zero =>
      have : (fun v : Fin 0 → ℝ => orderedGapProd (List.ofFn v)) = fun _ => 1 := by
        ext v; simp [orderedGapProd]
      rw [this]; exact measurable_const
    | succ n ih =>
      cases n with
      | zero =>
        have : (fun v : Fin 1 → ℝ => orderedGapProd (List.ofFn v)) = fun _ => 1 := by
          ext v; simp [orderedGapProd]
        rw [this]; exact measurable_const
      | succ m =>
        have hstep : (fun v : Fin (m + 2) → ℝ => orderedGapProd (List.ofFn v)) =
            fun v => |v 1 - v 0| * orderedGapProd (List.ofFn (fun i : Fin (m + 1) => v i.succ)) := by
          ext v
          simp [List.ofFn_succ, orderedGapProd]
        rw [hstep]
        refine (((measurable_pi_apply 1).sub (measurable_pi_apply 0)).abs).mul ?_
        exact ih.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ)
  have hsort_meas : ∀ (n : ℕ) (i : Fin n),
      Measurable (fun v : Fin n → ℝ => (v ∘ Tuple.sort v) i) := by
    intro n i
    refine measurable_of_Iic fun c => ?_
    change MeasurableSet {v : Fin n → ℝ | (v ∘ Tuple.sort v) i ≤ c}
    have heq : {v : Fin n → ℝ | (v ∘ Tuple.sort v) i ≤ c} =
        ⋃ S ∈ (Finset.univ.powersetCard (i.val + 1) : Finset (Finset (Fin n))),
          ⋂ j ∈ S, {v : Fin n → ℝ | v j ≤ c} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Set.mem_iInter, Function.comp_apply]
      constructor
      · intro hle
        let S : Finset (Fin n) := (Finset.univ.filter fun k : Fin n => k ≤ i).image (Tuple.sort v)
        refine ⟨S, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (Tuple.sort v).injective]
          have : (Finset.univ.filter fun k : Fin n => k ≤ i) = Finset.Iic i := by ext k; simp
          rw [this, Fin.card_Iic]
        · intro j hj
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (Tuple.monotone_sort v hk).trans hle
      · rintro ⟨S, hScard, hS⟩
        let T : Finset (Fin n) := S.image (Tuple.sort v).symm
        have hTcard : T.card = i.val + 1 := by
          rw [Finset.card_image_of_injective _ (Tuple.sort v).symm.injective, hScard]
        have hex : ∃ k ∈ T, i ≤ k := by
          by_contra hall
          push Not at hall
          have hsub : T ⊆ Finset.univ.filter fun k : Fin n => k < i := fun k hk => by
            simp [hall k hk]
          have hle_card : T.card ≤ i.val := by
            calc T.card ≤ (Finset.univ.filter fun k : Fin n => k < i).card := Finset.card_le_card hsub
              _ = (Finset.Iio i).card := by congr 1; ext k; simp
              _ = i.val := Fin.card_Iio i
          omega
        rcases hex with ⟨k, hk, hik⟩
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        have h1 : v (Tuple.sort v i) ≤ v (Tuple.sort v ((Tuple.sort v).symm j)) :=
          Tuple.monotone_sort v hik
        rw [Equiv.apply_symm_apply] at h1
        exact h1.trans (hS j hj)
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun S _ =>
      Finset.measurableSet_biInter _ fun j _ =>
        measurableSet_Iic.preimage (measurable_pi_apply j)
  have h1 : Measurable (fun x : Fin D.card → ℝ => x ∘ Tuple.sort x) :=
    measurable_pi_iff.mpr fun i => hsort_meas D.card i
  have h2 : Measurable (fun t : D → ℝ => fun i : Fin D.card => t (eFin i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (eFin i)
  exact (hgap_meas D.card).comp (h1.comp h2)

omit [Fintype V] in
/-- Product of `strictOrderedSimplex` integrals over a sigma-indexed family `Σ e : sD, Fin (r e)`. -/
lemma lintegral_sigma_strictOrderedSimplex
    (D : Finset (Sym2 V)) (r : D → ℕ)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (τ : Sym2 V → ℝ) (s : ℝ) (sD : Finset D) :
    (∫⁻ u : (Σ e : sD, Fin (r e.val)) → ℝ,
      ∏ e : sD, (strictOrderedSimplex s (r e.val)).indicator
        (fun w : Fin (r e.val) → ℝ =>
          ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * |w a - τ e.val.val|) * k e.val.val (w a)))
        (fun a => u ⟨e, a⟩)) =
    ∏ e ∈ sD, (2 * edgeMoment k τ s e) ^ (r e) / ((r e).factorial : ℝ≥0∞) := by
  induction sD using Finset.induction_on with
  | empty =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, MeasureTheory.lintegral_const, one_mul]
    change (Measure.pi fun _ : (Σ e : (∅ : Finset D), Fin (r e.val)) => (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]
    have : IsEmpty (Σ e : (∅ : Finset D), Fin (r e.val)) := ⟨fun ⟨⟨_, h⟩, _⟩ => Finset.notMem_empty _ h⟩
    simp
  | @insert e₀ tD he₀ ih =>
    let eSplit : (Σ e : ↥(insert e₀ tD), Fin (r e.val)) ≃
        Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) :=
      { toFun := fun ⟨⟨e, he⟩, a⟩ =>
          if h : e = e₀ then Sum.inl (h ▸ a)
          else Sum.inr ⟨⟨e, (Finset.mem_insert.mp he).resolve_left h⟩, a⟩
        invFun := fun
          | Sum.inl a => ⟨⟨e₀, Finset.mem_insert_self e₀ tD⟩, a⟩
          | Sum.inr ⟨⟨e, he⟩, a⟩ => ⟨⟨e, Finset.mem_insert_of_mem he⟩, a⟩
        left_inv := fun ⟨⟨e, he⟩, a⟩ => by
          by_cases h : e = e₀
          · subst h; simp
          · simp [h]
        right_inv := fun x => by
          cases x with
          | inl a => simp
          | inr p =>
            rcases p with ⟨⟨e, he⟩, a⟩
            have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
            simp [hne] }
    have hmp1 := MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) => ℝ) eSplit
    have hmp2 := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
      (fun _ : Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) => ℝ)
    let eTot := (MeasurableEquiv.piCongrLeft (fun _ : Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) => ℝ) eSplit).trans
      (MeasurableEquiv.sumPiEquivProdPi _)
    have hmp : MeasurePreserving eTot volume volume := hmp2.comp hmp1
    let g₀ : (Fin (r e₀) → ℝ) → ℝ≥0∞ :=
      (strictOrderedSimplex s (r e₀)).indicator fun w =>
        ∏ a : Fin (r e₀), (ENNReal.ofReal (2 * |w a - τ e₀.val|) * k e₀.val (w a))
    let gRest : ((Σ e : tD, Fin (r e.val)) → ℝ) → ℝ≥0∞ := fun u =>
      ∏ e : tD, (strictOrderedSimplex s (r e.val)).indicator
        (fun w : Fin (r e.val) → ℝ =>
          ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * |w a - τ e.val.val|) * k e.val.val (w a)))
        (fun a => u ⟨e, a⟩)
    have hg₀_meas : Measurable g₀ :=
      (Finset.measurable_prod _ fun a _ =>
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((measurable_pi_apply a).sub measurable_const).abs)).mul
        ((hk e₀.val).comp (measurable_pi_apply a))).indicator (strictOrderedSimplex_measurableSet s (r e₀))
    have hgRest_meas : Measurable gRest :=
      Finset.measurable_prod _ fun e _ =>
        ((Finset.measurable_prod _ fun a _ =>
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul ((measurable_pi_apply a).sub measurable_const).abs)).mul
          ((hk e.val.val).comp (measurable_pi_apply a))).indicator
          (strictOrderedSimplex_measurableSet s (r e.val))).comp
        (measurable_pi_iff.mpr fun a => measurable_pi_apply (⟨e, a⟩ : Σ e : tD, Fin (r e.val)))
    have heTot_inl : ∀ (u : (Σ e : ↥(insert e₀ tD), Fin (r e.val)) → ℝ) (a : Fin (r e₀)),
        (eTot u).1 a = u ⟨⟨e₀, Finset.mem_insert_self e₀ tD⟩, a⟩ := by
      intro u a
      change Equiv.piCongrLeft (fun _ : Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) => ℝ) eSplit u (Sum.inl a) = _
      have h1 : Sum.inl a = eSplit ⟨⟨e₀, Finset.mem_insert_self e₀ tD⟩, a⟩ := by simp [eSplit]
      rw [h1]
      simp
    have heTot_inr : ∀ (u : (Σ e : ↥(insert e₀ tD), Fin (r e.val)) → ℝ) (e : tD) (a : Fin (r e.val)),
        (eTot u).2 ⟨e, a⟩ = u ⟨⟨e.val, Finset.mem_insert_of_mem e.2⟩, a⟩ := by
      intro u e a
      change Equiv.piCongrLeft (fun _ : Fin (r e₀) ⊕ (Σ e : tD, Fin (r e.val)) => ℝ) eSplit u (Sum.inr ⟨e, a⟩) = _
      have hne : e.val ≠ e₀ := fun h => he₀ (h ▸ e.2)
      have h1 : Sum.inr ⟨e, a⟩ = eSplit ⟨⟨e.val, Finset.mem_insert_of_mem e.2⟩, a⟩ := by simp [eSplit, hne]
      rw [h1]
      simp
    have hrew : (fun u : (Σ e : ↥(insert e₀ tD), Fin (r e.val)) → ℝ =>
        ∏ e : ↥(insert e₀ tD), (strictOrderedSimplex s (r e.val)).indicator
          (fun w : Fin (r e.val) → ℝ =>
            ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * |w a - τ e.val.val|) * k e.val.val (w a)))
          (fun a => u ⟨e, a⟩)) =
        fun u => g₀ (eTot u).1 * gRest (eTot u).2 := by
      ext u
      have hprod_ins : (∏ e : ↥(insert e₀ tD), (strictOrderedSimplex s (r e.val)).indicator
          (fun w : Fin (r e.val) → ℝ =>
            ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * |w a - τ e.val.val|) * k e.val.val (w a)))
          (fun a => u ⟨e, a⟩)) =
        (strictOrderedSimplex s (r e₀)).indicator
          (fun w : Fin (r e₀) → ℝ =>
            ∏ a : Fin (r e₀), (ENNReal.ofReal (2 * |w a - τ e₀.val|) * k e₀.val (w a)))
          (fun a => u ⟨⟨e₀, Finset.mem_insert_self e₀ tD⟩, a⟩) *
        (∏ e : tD, (strictOrderedSimplex s (r e.val)).indicator
          (fun w : Fin (r e.val) → ℝ =>
            ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * |w a - τ e.val.val|) * k e.val.val (w a)))
          (fun a => u ⟨⟨e.val, Finset.mem_insert_of_mem e.2⟩, a⟩)) := by
        let eIns : ↥(insert e₀ tD) ≃ Unit ⊕ ↥tD :=
          { toFun := fun ⟨e, he⟩ =>
              if h : e = e₀ then Sum.inl ()
              else Sum.inr ⟨e, (Finset.mem_insert.mp he).resolve_left h⟩
            invFun := fun
              | Sum.inl () => ⟨e₀, Finset.mem_insert_self e₀ tD⟩
              | Sum.inr ⟨e, he⟩ => ⟨e, Finset.mem_insert_of_mem he⟩
            left_inv := fun ⟨e, he⟩ => by by_cases h : e = e₀ <;> simp [h]
            right_inv := fun
              | Sum.inl () => by simp
              | Sum.inr ⟨e, he⟩ => by have hne : e ≠ e₀ := fun h => he₀ (h ▸ he); simp [hne] }
        rw [← eIns.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique]
        rfl
      rw [hprod_ins]
      congr 1
      · congr 1; funext a; exact (heTot_inl u a).symm
      · refine Finset.prod_congr rfl fun e _ => ?_
        congr 1; funext a; exact (heTot_inr u e a).symm
    rw [hrew, hmp.lintegral_comp_emb eTot.measurableEmbedding (fun p => g₀ p.1 * gRest p.2),
      Measure.volume_eq_prod, MeasureTheory.lintegral_prod_mul hg₀_meas.aemeasurable hgRest_meas.aemeasurable,
      ih, Finset.prod_insert he₀]
    congr 1
    rw [MeasureTheory.lintegral_indicator (strictOrderedSimplex_measurableSet s (r e₀))]
    let f₀ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (2 * |t - τ e₀.val|) * k e₀.val t
    have hf₀_meas : Measurable f₀ :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.sub measurable_const).abs)).mul (hk e₀.val)
    have hae0 : (orderedSimplex s (r e₀) : Set (Fin (r e₀) → ℝ)) =ᵐ[volume]
        strictOrderedSimplex s (r e₀) := by
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (t := {w : Fin (r e₀) → ℝ | ¬ Function.Injective w}) ?_
          volume_not_injective_eq_zero
        intro w ⟨⟨hIcc, hmono⟩, hnot⟩ hinj
        exact hnot ⟨hIcc, fun a b hab =>
          lt_of_le_of_ne (hmono (le_of_lt hab)) (fun h => ne_of_lt hab (hinj h))⟩
      · have : strictOrderedSimplex s (r e₀) \ orderedSimplex s (r e₀) = ∅ := by
          ext w
          simp only [Set.mem_sdiff, strictOrderedSimplex, orderedSimplex, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          exact fun ⟨h1, h2⟩ h => h h1 h2.monotone
        rw [this, measure_empty]
    rw [← MeasureTheory.setLIntegral_congr hae0]
    have hfac := lintegral_orderedSimplex_prod f₀ hf₀_meas s (r e₀)
    have hmom : (∫⁻ t in Set.Icc 0 s, f₀ t) = 2 * edgeMoment k τ s e₀ := by
      unfold f₀ edgeMoment
      have h2 : ∀ t, ENNReal.ofReal (2 * |t - τ e₀.val|) * k e₀.val t =
          2 * (ENNReal.ofReal |t - τ e₀.val| * k e₀.val t) := by
        intro t
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
      simp_rw [h2]
      have hm0 : Measurable (fun t : ℝ => ENNReal.ofReal |t - τ e₀.val| * k e₀.val t) :=
        (ENNReal.measurable_ofReal.comp (measurable_id.sub measurable_const).abs).mul (hk e₀.val)
      exact MeasureTheory.lintegral_const_mul 2 hm0
    rw [hmom] at hfac
    have hfac_ne0 : ((r e₀).factorial : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (r e₀)).ne'
    have hfac_ne_top : ((r e₀).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← hfac, div_eq_mul_inv, mul_comm ((r e₀).factorial : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hfac_ne0 hfac_ne_top, mul_one]

/-- Predicate that a pair `(E, K)` (edge list `E : Fin l → Sym2 V` and kept indices `K : D → Fin l`)
has support `D` and repetition counts `r : D → ℕ` (so each `e ∈ D` occurs `1 + r e` times in `E`,
with `E (K e) = e`). -/
def IsValidRepConfig (D : Finset (Sym2 V)) (r : D → ℕ) (l : ℕ)
    (E : Fin l → Sym2 V) (K : D → Fin l) : Prop :=
  (∀ j : Fin l, E j ∈ D) ∧
  (∀ e : D, E (K e) = e.val) ∧
  (∀ e : D, (Finset.univ.filter fun j : Fin l => E j = e.val ∧ j ≠ K e).card = r e)

/-- The canonical index type `Idx D r := D ⊕ (Σ e : D, Fin (r e))` for kept + extra occurrences. -/
abbrev RepIdx (D : Finset (Sym2 V)) (r : D → ℕ) := D ⊕ (Σ e : D, Fin (r e))

/-- Edge associated to an index in `RepIdx D r`. -/
def repIdxEdge {D : Finset (Sym2 V)} {r : D → ℕ} : RepIdx D r → Sym2 V
  | Sum.inl e => e.val
  | Sum.inr ⟨e, _⟩ => e.val

/-- Given a valid `(E, K)` for `(D, r)`, build the canonical bijection `RepIdx D r ≃ Fin l`
mapping `.inl e ↦ K e` and `.inr ⟨e, a⟩` strictly increasingly onto `{j | E j = e ∧ j ≠ K e}`. -/
noncomputable def repConfigEquiv {D : Finset (Sym2 V)} {r : D → ℕ} {l : ℕ}
    {E : Fin l → Sym2 V} {K : D → Fin l} (h : IsValidRepConfig D r l E K) :
    RepIdx D r ≃ Fin l := by
  let S : D → Finset (Fin l) := fun e => Finset.univ.filter fun j : Fin l => E j = e.val ∧ j ≠ K e
  let emb : ∀ e : D, Fin (r e) ≃o S e := fun e =>
    (Finset.orderIsoOfFin (S e) (h.2.2 e))
  let toFun : RepIdx D r → Fin l
    | Sum.inl e => K e
    | Sum.inr ⟨e, a⟩ => (emb e a).val
  have hinj : Function.Injective toFun := by
    intro x₁ x₂ hEq
    cases x₁ with
    | inl e₁ =>
      cases x₂ with
      | inl e₂ =>
        have he : e₁.val = e₂.val := by rw [← h.2.1 e₁, ← h.2.1 e₂]; exact congrArg E hEq
        exact congrArg Sum.inl (Subtype.ext he)
      | inr p₂ =>
        rcases p₂ with ⟨e₂, a₂⟩
        have hmem := (emb e₂ a₂).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have he : e₁.val = e₂.val := by rw [← h.2.1 e₁, ← hmem.1]; exact congrArg E hEq
        have he' : e₁ = e₂ := Subtype.ext he
        subst he'
        exact absurd hEq.symm hmem.2
    | inr p₁ =>
      rcases p₁ with ⟨e₁, a₁⟩
      cases x₂ with
      | inl e₂ =>
        have hmem := (emb e₁ a₁).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have he : e₁.val = e₂.val := by rw [← h.2.1 e₂, ← hmem.1]; exact congrArg E hEq
        have he' : e₁ = e₂ := Subtype.ext he
        subst he'
        exact absurd hEq hmem.2
      | inr p₂ =>
        rcases p₂ with ⟨e₂, a₂⟩
        have hmem₁ := (emb e₁ a₁).2
        have hmem₂ := (emb e₂ a₂).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₁ hmem₂
        have he : e₁.val = e₂.val := by rw [← hmem₁.1, ← hmem₂.1]; exact congrArg E hEq
        have he' : e₁ = e₂ := Subtype.ext he
        subst he'
        have ha : a₁ = a₂ := (emb e₁).injective (Subtype.ext hEq)
        subst ha
        rfl
  have hsurj : Function.Surjective toFun := by
    intro j
    let e : D := ⟨E j, h.1 j⟩
    by_cases hjk : j = K e
    · exact ⟨Sum.inl e, hjk.symm⟩
    · have hjS : j ∈ S e := by simp [S, e, hjk]
      exact ⟨Sum.inr ⟨e, (emb e).symm ⟨j, hjS⟩⟩, by simp [toFun]⟩
  exact Equiv.ofBijective toFun ⟨hinj, hsurj⟩

omit [Fintype V] in
lemma repConfigEquiv_inl {D : Finset (Sym2 V)} {r : D → ℕ} {l : ℕ}
    {E : Fin l → Sym2 V} {K : D → Fin l} (h : IsValidRepConfig D r l E K) (e : D) :
    repConfigEquiv h (Sum.inl e) = K e := rfl

omit [Fintype V] in
lemma repConfigEquiv_edge {D : Finset (Sym2 V)} {r : D → ℕ} {l : ℕ}
    {E : Fin l → Sym2 V} {K : D → Fin l} (h : IsValidRepConfig D r l E K) (x : RepIdx D r) :
    E (repConfigEquiv h x) = repIdxEdge x := by
  cases x with
  | inl e => exact h.2.1 e
  | inr p =>
    rcases p with ⟨e, a⟩
    have hmem := (Finset.orderIsoOfFin _ (h.2.2 e) a).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.1

omit [Fintype V] in
lemma repConfigEquiv_inr_strictMono {D : Finset (Sym2 V)} {r : D → ℕ} {l : ℕ}
    {E : Fin l → Sym2 V} {K : D → Fin l} (h : IsValidRepConfig D r l E K) (e : D) :
    StrictMono (fun a : Fin (r e) => repConfigEquiv h (Sum.inr ⟨e, a⟩)) := by
  intro a₁ a₂ hlt
  exact (Finset.orderIsoOfFin _ (h.2.2 e)).strictMono hlt

omit [Fintype V] in
/-- **Key Merging Disjointness**: for fixed `(D, r, l)`, if two valid configurations `(E₁, K₁)` and
`(E₂, K₂)` produce the same merged time assignment `t₁ ∘ repConfigEquiv h₁ = t₂ ∘ repConfigEquiv h₂`
from strictly monotone tuples `t₁, t₂ : Fin l → ℝ`, then `(E₁, K₁) = (E₂, K₂)` and `t₁ = t₂`! -/
theorem repConfig_merging_injective {D : Finset (Sym2 V)} {r : D → ℕ} {l : ℕ}
    {E₁ E₂ : Fin l → Sym2 V} {K₁ K₂ : D → Fin l}
    (h₁ : IsValidRepConfig D r l E₁ K₁) (h₂ : IsValidRepConfig D r l E₂ K₂)
    {t₁ t₂ : Fin l → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (hEq : t₁ ∘ repConfigEquiv h₁ = t₂ ∘ repConfigEquiv h₂) :
    E₁ = E₂ ∧ K₁ = K₂ ∧ t₁ = t₂ := by
  let σ : Equiv.Perm (Fin l) := (repConfigEquiv h₁).symm.trans (repConfigEquiv h₂)
  have hcomp : t₁ = t₂ ∘ σ := by
    ext j
    have := congrFun hEq ((repConfigEquiv h₁).symm j)
    simpa [σ] using this
  have hσ := strictMono_comp_perm_eq_refl ht₁ ht₂ hcomp
  have hequiv : repConfigEquiv h₁ = repConfigEquiv h₂ := by
    ext x
    have hfun := Equiv.congr_fun hσ (repConfigEquiv h₁ x)
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply] at hfun
    exact congrArg Fin.val hfun.symm
  have ht : t₁ = t₂ := by rw [hcomp, hσ]; rfl
  have hK : K₁ = K₂ := by
    funext e
    rw [← repConfigEquiv_inl h₁ e, ← repConfigEquiv_inl h₂ e, hequiv]
  have hE : E₁ = E₂ := by
    funext j
    let x := (repConfigEquiv h₁).symm j
    have hx₁ : repConfigEquiv h₁ x = j := (repConfigEquiv h₁).apply_symm_apply j
    have hx₂ : repConfigEquiv h₂ x = j := by rw [← hequiv]; exact hx₁
    calc E₁ j = E₁ (repConfigEquiv h₁ x) := by rw [hx₁]
      _ = repIdxEdge x := repConfigEquiv_edge h₁ x
      _ = E₂ (repConfigEquiv h₂ x) := (repConfigEquiv_edge h₂ x).symm
      _ = E₂ j := by rw [hx₂]
  exact ⟨hE, hK, ht⟩

/-- Given a sorted tuple `t : Fin l → ℝ` and an edge sequence `E : Fin l → Sym2 V` with range `D`,
the nearest-kept-index region `nearRegion D τ E K` consists of times where `K e` is the kept
occurrence of `e ∈ D` (meaning `|t (K e) - τ e| ≤ |t j - τ e|` for every `j` with `E j = e`). -/
def nearRegion (D : Finset (Sym2 V)) (τ : Sym2 V → ℝ) {l : ℕ}
    (E : Fin l → Sym2 V) (K : D → Fin l) : Set (Fin l → ℝ) :=
  {t | ∀ (e : D) (j : Fin l), E j = e.val → |t (K e) - τ e.val| ≤ |t j - τ e.val|}

omit [Fintype V] [DecidableEq V] in
lemma nearRegion_measurableSet (D : Finset (Sym2 V)) (τ : Sym2 V → ℝ) {l : ℕ}
    (E : Fin l → Sym2 V) (K : D → Fin l) :
    MeasurableSet (nearRegion D τ E K) := by
  have : nearRegion D τ E K =
      ⋂ e : D, ⋂ j : Fin l, ⋂ (_ : E j = e.val),
        {t : Fin l → ℝ | |t (K e) - τ e.val| ≤ |t j - τ e.val|} := by
    ext t; simp [nearRegion]
  rw [this]
  refine MeasurableSet.iInter fun e => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le ?_ ?_
  · exact ((measurable_pi_apply (K e)).sub measurable_const).abs
  · exact ((measurable_pi_apply j).sub measurable_const).abs

omit [Fintype V] in
/-- Every `t : Fin l → ℝ` lies in `nearRegion D τ E K` for some valid kept-index selection `K`
(choosing a minimizer of `|t j - τ e|` among `{j | E j = e}`), provided `E` hits every `e ∈ D`. -/
lemma exists_nearRegion (D : Finset (Sym2 V)) (τ : Sym2 V → ℝ) {l : ℕ}
    (E : Fin l → Sym2 V) (hsurj : ∀ e ∈ D, ∃ j : Fin l, E j = e) (t : Fin l → ℝ) :
    ∃ K : D → Fin l, (∀ e : D, E (K e) = e.val) ∧ t ∈ nearRegion D τ E K := by
  have hmin : ∀ e : D, ∃ j₀ : Fin l, E j₀ = e.val ∧
      ∀ j : Fin l, E j = e.val → |t j₀ - τ e.val| ≤ |t j - τ e.val| := by
    intro e
    let S_e : Finset (Fin l) := Finset.univ.filter fun j => E j = e.val
    have hne : S_e.Nonempty := by
      rcases hsurj e.val e.2 with ⟨j, hj⟩
      exact ⟨j, by simp [S_e, hj]⟩
    obtain ⟨j₀, hj₀, hle⟩ := Finset.exists_min_image S_e (fun j => |t j - τ e.val|) hne
    simp only [S_e, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
    exact ⟨j₀, hj₀, fun j hj => hle j (by simp [S_e, hj])⟩
  choose K hKE hKmin using hmin
  exact ⟨K, hKE, hKmin⟩

omit [Fintype V] in
/-- Pointwise application of `(eq:lagword)` to a strictly monotone `t ∈ nearRegion D τ E K`
for a valid `(E, K)` configuration:
`orderedGapProd (List.ofFn t) ≤ sortedKeptGapProd D (t ∘ K) * ∏ e : D, ∏ a : Fin (r e), (2 * |t (π (.inr ⟨e, a⟩)) - τ e|)`. -/
theorem lagword_of_repConfig {D : Finset (Sym2 V)} {r : D → ℕ} {l : ℕ}
    {E : Fin l → Sym2 V} {K : D → Fin l} (h : IsValidRepConfig D r l E K)
    {τ : Sym2 V → ℝ} {t : Fin l → ℝ} (ht : StrictMono t) (hnear : t ∈ nearRegion D τ E K) :
    orderedGapProd (List.ofFn t) ≤
      sortedKeptGapProd D (t ∘ K) *
        ∏ e : D, ∏ a : Fin (r e), (2 * |t (repConfigEquiv h (Sum.inr ⟨e, a⟩)) - τ e.val|) := by
  -- Build tagged list `L` of length `l` with `Bool` flag = `(j ∈ Set.range K)`
  let isKept : Fin l → Bool := fun j => decide (∃ e : D, K e = j)
  let L : List (ℝ × Sym2 V × Bool) := List.ofFn fun j : Fin l => (t j, E j, isKept j)
  have hmap_fst : L.map Prod.fst = List.ofFn t := by
    simp [L, List.map_ofFn, Function.comp_def]
  have hsort : (L.map Prod.fst).Pairwise (· ≤ ·) := by
    rw [hmap_fst, List.pairwise_ofFn]
    exact fun i j hij => le_of_lt (ht hij)
  have hnear_L : ∀ p ∈ L, p.2.2 = false →
      ∃ q ∈ L, q.2.1 = p.2.1 ∧ q.2.2 = true ∧ |q.1 - τ p.2.1| ≤ |p.1 - τ p.2.1| := by
    intro p hp hfalse
    rw [List.mem_ofFn] at hp
    rcases hp with ⟨j, rfl⟩
    let e : D := ⟨E j, h.1 j⟩
    refine ⟨(t (K e), E (K e), isKept (K e)), List.mem_ofFn.mpr ⟨K e, rfl⟩, ?_, ?_, ?_⟩
    · exact h.2.1 e
    · simp only [isKept, decide_eq_true_eq]; exact ⟨e, rfl⟩
    · exact hnear e j rfl
  have hlag := lagword_prod_le τ L hsort hnear_L
  rw [hmap_fst] at hlag
  -- Identify the kept sublist with `t ∘ σ` for the unique order-preserving `σ : Fin D.card ≃ D`
  have hK_inj : Function.Injective K := by
    intro e₁ e₂ hEq
    have : e₁.val = e₂.val := by rw [← h.2.1 e₁, ← h.2.1 e₂, hEq]
    exact Subtype.ext this
  let Kset : Finset (Fin l) := Finset.univ.image K
  have hKcard : Kset.card = D.card := by
    rw [Finset.card_image_of_injective _ hK_inj, Finset.card_univ, Fintype.card_coe]
  let ordK : Fin D.card ≃o Kset := Finset.orderIsoOfFin Kset hKcard
  let σ : Fin D.card ≃ D :=
    ordK.toEquiv.trans (Equiv.ofBijective (fun e : D => (⟨K e, Finset.mem_image_of_mem K (Finset.mem_univ e)⟩ : Kset))
      ⟨fun _ _ hEq => hK_inj (congrArg Subtype.val hEq), fun ⟨j, hj⟩ => by
        rcases Finset.mem_image.mp hj with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩⟩).symm
  have hKσ : ∀ i : Fin D.card, K (σ i) = (ordK i).val := by
    intro i
    have := (Equiv.ofBijective (fun e : D => (⟨K e, Finset.mem_image_of_mem K (Finset.mem_univ e)⟩ : Kset))
      ⟨fun _ _ hEq => hK_inj (congrArg Subtype.val hEq), fun ⟨j, hj⟩ => by
        rcases Finset.mem_image.mp hj with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩⟩).apply_symm_apply (ordK i)
    exact congrArg Subtype.val this
  have hσ_strict : StrictMono ((t ∘ K) ∘ σ) := by
    intro a b hab
    change t (K (σ a)) < t (K (σ b))
    rw [hKσ, hKσ]
    exact ht (ordK.strictMono hab)
  have hkept_list : (L.filter fun p => p.2.2).map Prod.fst = List.ofFn ((t ∘ K) ∘ σ) := by
    -- Both lists are strictly sorted and have the exact same set of elements!
    have hflt_eq : (L.filter fun p => p.2.2).map Prod.fst =
        ((List.finRange l).filter fun j => isKept j).map t := by
      simp only [L, List.ofFn_eq_map, List.filter_map, List.map_map]
      rfl
    rw [hflt_eq]
    have hlen1 : (((List.finRange l).filter fun j => isKept j).map t).length = D.card := by
      rw [List.length_map]
      have hnd : ((List.finRange l).filter fun j => isKept j).Nodup :=
        (List.nodup_finRange l).filter _
      have htoFinset : ((List.finRange l).filter fun j => isKept j).toFinset = Kset := by
        ext j
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, isKept,
          decide_eq_true_eq, Kset, Finset.mem_image, Finset.mem_univ]
      rw [← List.toFinset_card_of_nodup hnd, htoFinset, hKcard]
    have hidx_eq : ((List.finRange l).filter fun j => isKept j) =
        List.ofFn (fun i : Fin D.card => (ordK i).val) := by
      have h1 : ((List.finRange l).filter fun j => isKept j).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange l).filter _
      have h2 : (List.ofFn fun i : Fin D.card => (ordK i).val).Pairwise (· < ·) := by
        rw [List.pairwise_ofFn]; exact fun a b hab => ordK.strictMono hab
      refine list_eq_of_pairwise_lt_mem_iff h1 h2 fun j => ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, isKept, decide_eq_true_eq,
        List.mem_ofFn]
      constructor
      · rintro ⟨e, rfl⟩
        exact ⟨ordK.symm ⟨K e, Finset.mem_image_of_mem K (Finset.mem_univ e)⟩,
          congrArg Subtype.val (ordK.apply_symm_apply _)⟩
      · rintro ⟨i, rfl⟩
        rcases Finset.mem_image.mp (ordK i).2 with ⟨e, _, he⟩
        exact ⟨e, he⟩
    rw [hidx_eq, List.map_ofFn]
    congr 1; funext i; exact congrArg t (hKσ i).symm
  -- Identify the non-kept product with the double `Finset.prod` over `e : D`, `a : Fin (r e)`
  have hnonkept_prod :
      ((L.filter fun p => !p.2.2).map fun p => 2 * |p.1 - τ p.2.1|).prod =
        ∏ e : D, ∏ a : Fin (r e), (2 * |t (repConfigEquiv h (Sum.inr ⟨e, a⟩)) - τ e.val|) := by
    have h1 : ((L.filter fun p => !p.2.2).map fun p => 2 * |p.1 - τ p.2.1|).prod =
        (((List.finRange l).filter fun j => !isKept j).map fun j => 2 * |t j - τ (E j)|).prod := by
      simp only [L, List.ofFn_eq_map, List.filter_map, List.map_map]; rfl
    rw [h1]
    let nonKeptSet : Finset (Fin l) := Finset.univ.filter fun j => !isKept j
    have h2 : (((List.finRange l).filter fun j => !isKept j).map fun j => 2 * |t j - τ (E j)|).prod =
        ∏ j ∈ nonKeptSet, (2 * |t j - τ (E j)|) := by
      have hnd : ((List.finRange l).filter fun j => !isKept j).Nodup :=
        (List.nodup_finRange l).filter _
      have hfin : ((List.finRange l).filter fun j => !isKept j).toFinset = nonKeptSet := by
        ext j; simp [nonKeptSet]
      rw [← hfin, List.prod_toFinset _ hnd]
    rw [h2, ← Fintype.prod_sigma (f := fun p : (Σ e : D, Fin (r e)) =>
      2 * |t (repConfigEquiv h (Sum.inr p)) - τ p.1.val|)]
    symm
    refine Finset.prod_bij (fun (p : Σ e : D, Fin (r e)) _ => repConfigEquiv h (Sum.inr p)) ?_ ?_ ?_ ?_
    · intro p _
      simp only [nonKeptSet, Finset.mem_filter, Finset.mem_univ, true_and, isKept,
        Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨e, he⟩
      have he' : repConfigEquiv h (Sum.inl e) = repConfigEquiv h (Sum.inr p) := by
        rw [repConfigEquiv_inl]; exact he
      exact Sum.inl_ne_inr ((repConfigEquiv h).injective he')
    · intro p₁ _ p₂ _ hEq
      exact Sum.inr.inj ((repConfigEquiv h).injective hEq)
    · intro j hj
      have hnotK : ∀ e : D, (repConfigEquiv h).symm j ≠ Sum.inl e := by
        intro e hcontra
        simp only [nonKeptSet, Finset.mem_filter, Finset.mem_univ, true_and, isKept,
          Bool.not_eq_true', decide_eq_false_iff_not] at hj
        have : K e = j := by
          rw [← repConfigEquiv_inl h e, ← hcontra, (repConfigEquiv h).apply_symm_apply]
        exact hj ⟨e, this⟩
      cases h' : (repConfigEquiv h).symm j with
      | inl e => exact absurd h' (hnotK e)
      | inr p =>
        refine ⟨p, Finset.mem_univ p, ?_⟩
        rw [← h', (repConfigEquiv h).apply_symm_apply]
    · intro p _
      have hE_eq : E (repConfigEquiv h (Sum.inr p)) = p.1.val := by
        rw [repConfigEquiv_edge h (Sum.inr p)]; rfl
      rw [hE_eq]
  rw [hkept_list, ← sortedKeptGapProd_eq_of_strictMono hσ_strict, hnonkept_prod] at hlag
  exact hlag

/-- Sum of `edgeWordWeight k s E` over all allowed edge sequences `E : Fin l → Sym2 V`
with support `D` and exact repetition counts `r : D → ℕ`. -/
noncomputable def fixedRepEdgeSum (D : Finset (Sym2 V))
    (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) (r : D → ℕ) (l : ℕ) : ℝ≥0∞ :=
  ∑ E ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
    AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1),
    edgeWordWeight k s E

/-- **Fixed-repetition-vector Summation Rule** (Measure-Theoretic Core of Section 3.1):
For any nonempty finite edge support `D`, fixed repetition counts `r : D → ℕ`, allowed predicate
`AllowedE`, measurable kernels `k`, centres `τ`, and time horizon `s ≥ 0`,
summing `edgeWordWeight k s E` over all allowed edge sequences `E : Fin l → Sym2 V` whose range
is `D` and whose edge counts equal `1 + r e` (for each `e ∈ D`) is bounded by:
`(∏ e : D, (2 * edgeMoment k τ s e) ^ (r e) / (r e).factorial) *
  ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Icc 0 s) ∧ P t}, (∏ e : D, k e (t e)) * ofReal (sortedKeptGapProd D t)`. -/
theorem summation_rule_fixed_reps
    (D : Finset (Sym2 V)) (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (r : D → ℕ) (l : ℕ)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (τ : Sym2 V → ℝ) (s : ℝ)
    (P : (D → ℝ) → Prop) (hP_meas : MeasurableSet {t : D → ℝ | P t})
    (hP_realized : ∀ (E : Fin l → Sym2 V) (K : D → Fin l),
      AllowedE E → IsValidRepConfig D r l E K →
      ∀ t ∈ strictOrderedSimplex s l, t ∈ nearRegion D τ E K → P (t ∘ K)) :
    fixedRepEdgeSum D AllowedE k s r l ≤
      (∏ e : D, (2 * edgeMoment k τ s e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) *
        ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
          (∏ e : D, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D t) := by
  unfold fixedRepEdgeSum
  -- Define the finite set of allowed valid `(E, K)` configurations for `(D, r, l)`
  let ValidPairs : Finset ((Fin l → Sym2 V) × (D → Fin l)) :=
    Finset.univ.filter fun p => AllowedE p.1 ∧ IsValidRepConfig D r l p.1 p.2
  -- Step 1: Bound each `edgeWordWeight k s E` by summing over `K` in `ValidPairs` on `strictOrderedSimplex s l ∩ nearRegion`
  have hstep1 :
      (∑ E ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
          AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1),
        edgeWordWeight k s E) ≤
      ∑ p ∈ ValidPairs,
        ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D τ p.1 p.2,
          (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)) := by
    -- First replace `orderedSimplex s l` by `strictOrderedSimplex s l` (equal a.e.)
    have hae_simplex : (orderedSimplex s l : Set (Fin l → ℝ)) =ᵐ[volume] strictOrderedSimplex s l := by
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : orderedSimplex s l \ strictOrderedSimplex s l ⊆
            {t : Fin l → ℝ | ¬ Function.Injective t} := by
          intro t ⟨⟨hIcc, hmono⟩, hnot⟩ hinj
          exact hnot ⟨hIcc, fun a b hab =>
            lt_of_le_of_ne (hmono (le_of_lt hab)) (fun h => ne_of_lt hab (hinj h))⟩
        exact measure_mono_null hsub volume_not_injective_eq_zero
      · have : strictOrderedSimplex s l \ orderedSimplex s l = ∅ := by
          ext t
          simp only [Set.mem_sdiff, strictOrderedSimplex, orderedSimplex, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          exact fun ⟨h1, h2⟩ h => h h1 h2.monotone
        rw [this, measure_empty]
    -- Partition `ValidPairs` by first coordinate `E`
    have hE_bound : ∀ E ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
        AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1),
        edgeWordWeight k s E ≤
          ∑ K ∈ (Finset.univ.filter fun K : D → Fin l => IsValidRepConfig D r l E K),
            ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D τ E K,
              (∏ j : Fin l, k (E j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)) := by
      intro E hE
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
      unfold edgeWordWeight
      rw [MeasureTheory.setLIntegral_congr hae_simplex]
      have hsurj : ∀ e ∈ D, ∃ j : Fin l, E j = e := by
        intro e he
        have hpos : 0 < (Finset.univ.filter fun j : Fin l => E j = e).card := by
          rw [hE.2.2 ⟨e, he⟩]; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      have hcov : strictOrderedSimplex s l ⊆
          ⋃ K ∈ (Finset.univ.filter fun K : D → Fin l => IsValidRepConfig D r l E K),
            (strictOrderedSimplex s l ∩ nearRegion D τ E K) := by
        intro t ht
        obtain ⟨K, hKE, hKnear⟩ := exists_nearRegion D τ E hsurj t
        refine Set.mem_biUnion ?_ ⟨ht, hKnear⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hE.2.1, hKE, fun e => ?_⟩
        have hcard_e := hE.2.2 e
        have herase : (Finset.univ.filter fun j : Fin l => E j = e.val ∧ j ≠ K e) =
            (Finset.univ.filter fun j : Fin l => E j = e.val).erase (K e) := by
          ext j; simp [and_comm]
        rw [herase, Finset.card_erase_of_mem (by simp [hKE e]), hcard_e]
        omega
      exact (MeasureTheory.lintegral_mono_set hcov).trans (lintegral_biUnion_finset_le' _ _ _)
    calc (∑ E ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
            AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1),
          edgeWordWeight k s E)
        ≤ ∑ E ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
            AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1),
          ∑ K ∈ (Finset.univ.filter fun K : D → Fin l => IsValidRepConfig D r l E K),
            ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D τ E K,
              (∏ j : Fin l, k (E j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)) :=
          Finset.sum_le_sum hE_bound
      _ ≤ ∑ p ∈ ValidPairs,
            ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D τ p.1 p.2,
              (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)) := by
          rw [Finset.sum_sigma']
          have hinj : ∀ a ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
              AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1).sigma
              (fun E => Finset.univ.filter fun K : D → Fin l => IsValidRepConfig D r l E K),
              (a.1, a.2) ∈ ValidPairs := by
            intro a ha
            rw [Finset.mem_sigma] at ha
            simp only [ValidPairs, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ⟨ha.1.1, ha.2⟩
          rw [← Finset.sum_image (f := fun p : (Fin l → Sym2 V) × (D → Fin l) =>
            ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D τ p.1 p.2,
              (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)))
            (g := fun a : Σ _ : Fin l → Sym2 V, D → Fin l => (a.1, a.2))
            (fun ⟨e₁, k₁⟩ _ ⟨e₂, k₂⟩ _ hEq => by cases hEq; rfl)]
          exact Finset.sum_le_sum_of_subset fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
            exact hinj a ha
  -- Step 2: Push each `(E, K)` integral into `RepIdx D r → ℝ` using `repConfigEquiv`,
  -- apply `lagword_of_repConfig`, and sum over pairwise-disjoint images!
  let G_y : (RepIdx D r → ℝ) → ℝ≥0∞ := fun y =>
    ((∏ e : D, k e.val (y (Sum.inl e))) *
      ENNReal.ofReal (sortedKeptGapProd D (fun e => y (Sum.inl e)))) *
    ∏ e : D, ∏ a : Fin (r e),
      (ENNReal.ofReal (2 * |y (Sum.inr ⟨e, a⟩) - τ e.val|) * k e.val (y (Sum.inr ⟨e, a⟩)))
  let GoodY : Set (RepIdx D r → ℝ) :=
    {y | (∀ e : D, y (Sum.inl e) ∈ Set.Icc 0 s) ∧ P (fun e => y (Sum.inl e)) ∧
         (∀ e : D, (fun a : Fin (r e) => y (Sum.inr ⟨e, a⟩)) ∈ strictOrderedSimplex s (r e))}
  let imgSet : ∀ p : (Fin l → Sym2 V) × (D → Fin l), IsValidRepConfig D r l p.1 p.2 →
      Set (RepIdx D r → ℝ) := fun p hp =>
    (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) (repConfigEquiv hp)) ⁻¹'
      (strictOrderedSimplex s l ∩ nearRegion D τ p.1 p.2)
  have himg_meas : ∀ (p : (Fin l → Sym2 V) × (D → Fin l)) (hp : IsValidRepConfig D r l p.1 p.2),
      MeasurableSet (imgSet p hp) := fun p hp =>
    ((strictOrderedSimplex_measurableSet s l).inter (nearRegion_measurableSet D τ p.1 p.2)).preimage
      (MeasurableEquiv.piCongrLeft _ (repConfigEquiv hp)).measurable
  have himg_sub : ∀ (p : (Fin l → Sym2 V) × (D → Fin l)) (hall : AllowedE p.1)
      (hp : IsValidRepConfig D r l p.1 p.2),
      imgSet p hp ⊆ GoodY := by
    intro p hall hp y hy
    rcases hy with ⟨⟨hIcc, hstrict⟩, hnear⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e
      have := hIcc (repConfigEquiv hp (Sum.inl e))
      simpa [MeasurableEquiv.piCongrLeft] using this
    · have hP := hP_realized p.1 p.2 hall hp _ ⟨hIcc, hstrict⟩ hnear
      have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) (repConfigEquiv hp) y) ∘ p.2 =
          fun e => y (Sum.inl e) := by
        funext e
        change (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) (repConfigEquiv hp) y)
          (repConfigEquiv hp (Sum.inl e)) = y (Sum.inl e)
        simp [MeasurableEquiv.piCongrLeft]
      rwa [heq] at hP
    · intro e
      refine ⟨fun a => by
        have := hIcc (repConfigEquiv hp (Sum.inr ⟨e, a⟩))
        simpa [MeasurableEquiv.piCongrLeft] using this, ?_⟩
      intro a₁ a₂ hlt
      have h1 := hstrict (repConfigEquiv_inr_strictMono hp e hlt)
      simpa [MeasurableEquiv.piCongrLeft] using h1
  have himg_disj : Set.Pairwise (ValidPairs : Set _) (fun p₁ p₂ =>
      Disjoint
        (if h₁ : IsValidRepConfig D r l p₁.1 p₁.2 then imgSet p₁ h₁ else ∅)
        (if h₂ : IsValidRepConfig D r l p₂.1 p₂.2 then imgSet p₂ h₂ else ∅)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have h₁ : IsValidRepConfig D r l p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2.2
    have h₂ : IsValidRepConfig D r l p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2.2
    simp only [h₁, h₂, ↓reduceDIte]
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    let t₁ := MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) (repConfigEquiv h₁) y
    let t₂ := MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) (repConfigEquiv h₂) y
    have ht₁ : StrictMono t₁ := hy₁.1.2
    have ht₂ : StrictMono t₂ := hy₂.1.2
    have hEq : t₁ ∘ repConfigEquiv h₁ = t₂ ∘ repConfigEquiv h₂ := by
      ext x; simp [t₁, t₂, MeasurableEquiv.piCongrLeft]
    obtain ⟨hE, hK, _⟩ := repConfig_merging_injective h₁ h₂ ht₁ ht₂ hEq
    exact hne (Prod.ext hE hK)
  have hterm_push : ∀ p ∈ ValidPairs,
      (∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D τ p.1 p.2,
          (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t))) ≤
      ∫⁻ y in (if hp : IsValidRepConfig D r l p.1 p.2 then imgSet p hp else ∅), G_y y := by
    intro p hp
    have hvalid : IsValidRepConfig D r l p.1 p.2 := (Finset.mem_filter.mp hp).2.2
    simp only [hvalid, ↓reduceDIte]
    let eRep := repConfigEquiv hvalid
    have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin l => ℝ) eRep
    -- Push forward via `eRep.symm`
    have hpoint : ∀ t ∈ strictOrderedSimplex s l ∩ nearRegion D τ p.1 p.2,
        (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)) ≤
          G_y (t ∘ eRep) := by
      intro t ⟨⟨_, ht_strict⟩, ht_near⟩
      have hlag := lagword_of_repConfig hvalid ht_strict ht_near
      have hgap_nn : 0 ≤ sortedKeptGapProd D (t ∘ p.2) := by
        unfold sortedKeptGapProd; exact orderedGapProd_nonneg _
      have hofReal : ENNReal.ofReal (orderedGapProd (List.ofFn t)) ≤
          ENNReal.ofReal (sortedKeptGapProd D (t ∘ p.2)) *
            ∏ e : D, ∏ a : Fin (r e), ENNReal.ofReal (2 * |t (eRep (Sum.inr ⟨e, a⟩)) - τ e.val|) := by
        refine (ENNReal.ofReal_le_ofReal hlag).trans ?_
        rw [ENNReal.ofReal_mul hgap_nn,
          ENNReal.ofReal_prod_of_nonneg (fun e _ => Finset.prod_nonneg fun a _ => by positivity)]
        refine le_of_eq (congrArg _ (Finset.prod_congr rfl fun e _ => ?_))
        exact ENNReal.ofReal_prod_of_nonneg (fun a _ => by positivity)
      have hk_split : (∏ j : Fin l, k (p.1 j) (t j)) =
          (∏ e : D, k e.val (t (eRep (Sum.inl e)))) *
            ∏ e : D, ∏ a : Fin (r e), k e.val (t (eRep (Sum.inr ⟨e, a⟩))) := by
        rw [← Equiv.prod_comp eRep (fun j => k (p.1 j) (t j)), Fintype.prod_sum_type, Fintype.prod_sigma]
        congr 1
        · refine Finset.prod_congr rfl fun e _ => ?_
          rw [repConfigEquiv_edge hvalid (Sum.inl e)]; rfl
        · refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun a _ => ?_
          rw [repConfigEquiv_edge hvalid (Sum.inr ⟨e, a⟩)]; rfl
      have hkept_fn : (t ∘ p.2) = fun e => (t ∘ eRep) (Sum.inl e) := by
        funext e; exact congrArg t (repConfigEquiv_inl hvalid e).symm
      calc (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t))
          ≤ (∏ j : Fin l, k (p.1 j) (t j)) *
              (ENNReal.ofReal (sortedKeptGapProd D (t ∘ p.2)) *
                ∏ e : D, ∏ a : Fin (r e), ENNReal.ofReal (2 * |t (eRep (Sum.inr ⟨e, a⟩)) - τ e.val|)) :=
            mul_le_mul' le_rfl hofReal
        _ = G_y (t ∘ eRep) := by
            rw [hk_split, hkept_fn]
            simp only [G_y, Function.comp_apply]
            have hprod_mul :
                (∏ e : D, ∏ a : Fin (r e), k e.val (t (eRep (Sum.inr ⟨e, a⟩)))) *
                (∏ e : D, ∏ a : Fin (r e), ENNReal.ofReal (2 * |t (eRep (Sum.inr ⟨e, a⟩)) - τ e.val|)) =
                ∏ e : D, ∏ a : Fin (r e),
                  (ENNReal.ofReal (2 * |t (eRep (Sum.inr ⟨e, a⟩)) - τ e.val|) * k e.val (t (eRep (Sum.inr ⟨e, a⟩)))) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun e _ => ?_
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun a _ => mul_comm _ _
            calc ((∏ e : D, k e.val (t (eRep (Sum.inl e)))) *
                    ∏ e : D, ∏ a : Fin (r e), k e.val (t (eRep (Sum.inr ⟨e, a⟩)))) *
                  (ENNReal.ofReal (sortedKeptGapProd D fun e => t (eRep (Sum.inl e))) *
                    ∏ e : D, ∏ a : Fin (r e), ENNReal.ofReal (2 * |t (eRep (Sum.inr ⟨e, a⟩)) - τ e.val|))
                = ((∏ e : D, k e.val (t (eRep (Sum.inl e)))) *
                    ENNReal.ofReal (sortedKeptGapProd D fun e => t (eRep (Sum.inl e)))) *
                  ((∏ e : D, ∏ a : Fin (r e), k e.val (t (eRep (Sum.inr ⟨e, a⟩)))) *
                    ∏ e : D, ∏ a : Fin (r e), ENNReal.ofReal (2 * |t (eRep (Sum.inr ⟨e, a⟩)) - τ e.val|)) := by ring
              _ = _ := by rw [hprod_mul]
    have hmeas_S := (strictOrderedSimplex_measurableSet s l).inter (nearRegion_measurableSet D τ p.1 p.2)
    calc (∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D τ p.1 p.2,
            (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)))
        ≤ ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D τ p.1 p.2, G_y (t ∘ eRep) :=
          MeasureTheory.setLIntegral_mono' hmeas_S hpoint
      _ = ∫⁻ y in imgSet p hvalid, G_y y := by
          symm
          calc ∫⁻ y in imgSet p hvalid, G_y y
              = ∫⁻ y in (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) eRep) ⁻¹'
                  (strictOrderedSimplex s l ∩ nearRegion D τ p.1 p.2),
                  (fun t : Fin l → ℝ => G_y (t ∘ eRep))
                    (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) eRep y) := by
                refine MeasureTheory.setLIntegral_congr_fun (himg_meas p hvalid) fun y _ => ?_
                congr 1; ext x; simp [MeasurableEquiv.piCongrLeft]
            _ = ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D τ p.1 p.2, G_y (t ∘ eRep) := by
                exact hmp.setLIntegral_comp_preimage_emb
                  (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) eRep).measurableEmbedding
                  (fun t => G_y (t ∘ eRep)) _
  -- Step 3: Sum over `ValidPairs` using disjointness inside `GoodY`, then split via `sumPiEquivProdPi` + Tonelli!
  have hsum_good :
      (∑ p ∈ ValidPairs,
        ∫⁻ y in (if hp : IsValidRepConfig D r l p.1 p.2 then imgSet p hp else ∅), G_y y) ≤
      ∫⁻ y in GoodY, G_y y := by
    rw [← MeasureTheory.lintegral_biUnion_finset (s := ValidPairs) himg_disj
      (fun p hp => by
        have hvalid : IsValidRepConfig D r l p.1 p.2 := (Finset.mem_filter.mp hp).2.2
        simp only [hvalid, ↓reduceDIte]
        exact himg_meas p hvalid)]
    refine MeasureTheory.lintegral_mono_set ?_
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨p, hp, hyp⟩
    have hall : AllowedE p.1 := (Finset.mem_filter.mp hp).2.1
    have hvalid : IsValidRepConfig D r l p.1 p.2 := (Finset.mem_filter.mp hp).2.2
    simp only [hvalid, ↓reduceDIte] at hyp
    exact himg_sub p hall hvalid hyp
  -- Step 4: Evaluate `∫⁻ y in GoodY, G_y y` by Tonelli + `lintegral_orderedSimplex_prod`
  have heval_good :
      (∫⁻ y in GoodY, G_y y) =
      (∏ e : D, (2 * edgeMoment k τ s e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) *
        ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
          (∏ e : D, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D t) := by
    let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : RepIdx D r => ℝ)
    have hmpSum := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : RepIdx D r => ℝ)
    let S₁ : Set (D → ℝ) := {t | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t}
    let S₂ : Set ((Σ e : D, Fin (r e)) → ℝ) :=
      {u | ∀ e : D, (fun a : Fin (r e) => u ⟨e, a⟩) ∈ strictOrderedSimplex s (r e)}
    let F₁ : (D → ℝ) → ℝ≥0∞ := fun t => (∏ e : D, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D t)
    let F₂ : ((Σ e : D, Fin (r e)) → ℝ) → ℝ≥0∞ := fun u =>
      ∏ e : D, ∏ a : Fin (r e), (ENNReal.ofReal (2 * |u ⟨e, a⟩ - τ e.val|) * k e.val (u ⟨e, a⟩))
    have hGood_eq : GoodY = eSum ⁻¹' (S₁ ×ˢ S₂) := by
      ext y
      simp only [GoodY, eSum, S₁, S₂, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq,
        MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.coe_mk, Equiv.sumPiEquivProdPi_apply]
      tauto
    have hG_eq : ∀ y, G_y y = F₁ (eSum y).1 * F₂ (eSum y).2 := fun _ => rfl
    rw [hGood_eq]
    have h1 : (∫⁻ y in eSum ⁻¹' (S₁ ×ˢ S₂), G_y y) =
        ∫⁻ p in S₁ ×ˢ S₂, F₁ p.1 * F₂ p.2 := by
      exact hmpSum.setLIntegral_comp_preimage_emb eSum.measurableEmbedding (fun p => F₁ p.1 * F₂ p.2) (S₁ ×ˢ S₂)
    rw [h1]
    have hS₁_meas : MeasurableSet S₁ := by
      have hIcc : MeasurableSet {t : D → ℝ | ∀ e : D, t e ∈ Set.Icc 0 s} := by
        have : {t : D → ℝ | ∀ e : D, t e ∈ Set.Icc 0 s} =
            ⋂ e : D, (fun t : D → ℝ => t e) ⁻¹' Set.Icc 0 s := by ext t; simp
        rw [this]
        exact MeasurableSet.iInter fun e => measurableSet_Icc.preimage (measurable_pi_apply e)
      exact hIcc.inter hP_meas
    have hS₂_meas : MeasurableSet S₂ := by
      have : S₂ = ⋂ e : D, (fun u : (Σ e : D, Fin (r e)) → ℝ => fun a : Fin (r e) => u ⟨e, a⟩) ⁻¹'
          strictOrderedSimplex s (r e) := by ext u; simp [S₂]
      rw [this]
      refine MeasurableSet.iInter fun e => (strictOrderedSimplex_measurableSet s (r e)).preimage ?_
      exact measurable_pi_iff.mpr fun a => measurable_pi_apply (⟨e, a⟩ : Σ e : D, Fin (r e))
    have hF₁_meas : Measurable F₁ :=
      (Finset.measurable_prod _ fun e _ => (hk e.val).comp (measurable_pi_apply e)).mul
        (ENNReal.measurable_ofReal.comp (measurable_sortedKeptGapProd D))
    have hF₂_meas : Measurable F₂ := by
      refine Finset.measurable_prod _ fun e _ => Finset.measurable_prod _ fun a _ => ?_
      exact (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_pi_apply (⟨e, a⟩ : Σ e : D, Fin (r e))).sub measurable_const).abs)).mul
        ((hk e.val).comp (measurable_pi_apply (⟨e, a⟩ : Σ e : D, Fin (r e))))
    rw [← MeasureTheory.lintegral_indicator (hS₁_meas.prod hS₂_meas)]
    have hind_prod : (S₁ ×ˢ S₂).indicator (fun p : (D → ℝ) × ((Σ e : D, Fin (r e)) → ℝ) => F₁ p.1 * F₂ p.2) =
        fun p => S₁.indicator F₁ p.1 * S₂.indicator F₂ p.2 := by
      ext ⟨t, u⟩
      by_cases h1 : t ∈ S₁ <;> by_cases h2 : u ∈ S₂ <;> simp [h1, h2]
    rw [hind_prod, Measure.volume_eq_prod,
      MeasureTheory.lintegral_prod_mul (hF₁_meas.indicator hS₁_meas).aemeasurable
        (hF₂_meas.indicator hS₂_meas).aemeasurable]
    rw [MeasureTheory.lintegral_indicator hS₁_meas, MeasureTheory.lintegral_indicator hS₂_meas, mul_comm]
    congr 1
    have hfull := lintegral_sigma_strictOrderedSimplex D r k hk τ s Finset.univ
    let eUniv : (Σ e : (Finset.univ : Finset D), Fin (r e.val)) ≃ (Σ e : D, Fin (r e)) :=
      { toFun := fun ⟨e, a⟩ => ⟨e.val, a⟩
        invFun := fun ⟨e, a⟩ => ⟨⟨e, Finset.mem_univ e⟩, a⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hmpU := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Σ e : D, Fin (r e) => ℝ) eUniv
    have hlhs : (∫⁻ u in S₂, F₂ u) =
        ∫⁻ u : (Σ e : (Finset.univ : Finset D), Fin (r e.val)) → ℝ,
          ∏ e : (Finset.univ : Finset D), (strictOrderedSimplex s (r e.val)).indicator
            (fun w : Fin (r e.val) → ℝ =>
              ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * |w a - τ e.val.val|) * k e.val.val (w a)))
            (fun a => u ⟨e, a⟩) := by
      rw [← MeasureTheory.lintegral_indicator hS₂_meas]
      rw [← hmpU.lintegral_comp_emb (MeasurableEquiv.piCongrLeft _ eUniv).measurableEmbedding]
      congr 1; ext u
      have heU : ∀ (e : (Finset.univ : Finset D)) (a : Fin (r e.val)),
          MeasurableEquiv.piCongrLeft (fun _ : Σ e : D, Fin (r e) => ℝ) eUniv u ⟨e.val, a⟩ = u ⟨e, a⟩ := by
        intro e a
        change Equiv.piCongrLeft (fun _ : Σ e : D, Fin (r e) => ℝ) eUniv u (eUniv ⟨e, a⟩) = u ⟨e, a⟩
        simpa using Equiv.piCongrLeft_apply_apply (fun _ : Σ e : D, Fin (r e) => ℝ) eUniv u ⟨e, a⟩
      by_cases hu : MeasurableEquiv.piCongrLeft (fun _ => ℝ) eUniv u ∈ S₂
      · rw [Set.indicator_of_mem hu]
        simp only [F₂]
        rw [← Finset.prod_attach Finset.univ]
        refine Finset.prod_congr rfl fun e _ => ?_
        have he_mem : (fun a : Fin (r e.val) => u ⟨e, a⟩) ∈ strictOrderedSimplex s (r e.val) := by
          have := hu e.val
          convert this using 1
          funext a; exact (heU e a).symm
        rw [Set.indicator_of_mem he_mem]
        refine Finset.prod_congr rfl fun a _ => by rw [heU e a]
      · rw [Set.indicator_of_notMem hu]
        simp only [S₂, Set.mem_ofPred_eq, not_forall] at hu
        rcases hu with ⟨e₀, he₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨e₀, Finset.mem_univ e₀⟩) ?_
        refine Set.indicator_of_notMem ?_ _
        intro hmem
        apply he₀
        convert hmem using 1
        funext a; exact heU ⟨e₀, Finset.mem_univ e₀⟩ a
    rw [hlhs, hfull]
  exact hstep1.trans ((Finset.sum_le_sum hterm_push).trans (hsum_good.trans (le_of_eq heval_good)))

/-- Helper: `∑' k : ℕ, (x : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞) = ENNReal.ofReal (Real.exp x.toReal)`
for any finite `x : ℝ≥0∞` (`x ≠ ⊤`). -/
theorem ennreal_tsum_pow_div_factorial {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (∑' k : ℕ, x ^ k / (k.factorial : ℝ≥0∞)) = ENNReal.ofReal (Real.exp x.toReal) := by
  have hx_eq : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsumm : Summable (fun k : ℕ => x.toReal ^ k / (k.factorial : ℝ)) := by
    have := Real.summable_pow_div_factorial x.toReal
    simpa [div_eq_mul_inv] using this
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
  congr 1; funext k
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_natCast, ← hx_eq]

/-- Weighted sum of `edgeWordWeight k s E` (with the `2^(l+1)` vertex-choice multiplicity)
over all allowed edge sequences `E` of length `l = D.card + ∑ e : D, r e` having exact repetition
vector `r : D → ℕ` on support `D`. -/
noncomputable def fixedRepWeightedSum (D : Finset (Sym2 V))
    (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) (r : D → ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (D.card + (∑ e : D, r e) + 1) *
    fixedRepEdgeSum D AllowedE k s r (D.card + ∑ e : D, r e)

/-- Helper: algebraic per-repetition bound in `ℝ≥0∞`, factoring out `2^(D.card + 1) * z_reg⁻¹ ^ m₁`. -/
lemma summation_rule_term_algebra {ι : Type*} [Fintype ι]
    (D_card m₁ : ℕ) (RegI : Set ι) (r : ι → ℕ)
    (z_reg : ℝ≥0∞) (hz_ge1 : 1 ≤ z_reg) (hz_ne_top : z_reg ≠ ⊤)
    (hm₁ : m₁ ≤ (Finset.univ.filter fun e : ι => e ∈ RegI ∧ 1 ≤ r e).card)
    (m_val : ι → ℝ≥0∞) (I_kept : ℝ≥0∞) :
    (2 : ℝ≥0∞) ^ (D_card + (∑ e : ι, r e) + 1) *
      ((∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) * I_kept) ≤
    2 * (2 : ℝ≥0∞) ^ D_card * (z_reg⁻¹) ^ m₁ * I_kept *
      ∏ e : ι, (4 * ((if e ∈ RegI then z_reg else 1) * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞) := by
  let z : ι → ℝ≥0∞ := fun e => if e ∈ RegI then z_reg else 1
  have hz_pos : ∀ e, 1 ≤ z e := fun e => by dsimp only [z]; split_ifs <;> [exact hz_ge1; exact le_rfl]
  have hpow2 : (2 : ℝ≥0∞) ^ (D_card + (∑ e : ι, r e) + 1) =
      2 * (2 : ℝ≥0∞) ^ D_card * ∏ e : ι, (2 : ℝ≥0∞) ^ (r e) := by
    have h1 : D_card + (∑ e : ι, r e) + 1 = 1 + D_card + ∑ e : ι, r e := by omega
    rw [h1, pow_add, pow_add, pow_one, Finset.prod_pow_eq_pow_sum]
  have hz_gain : (1 : ℝ≥0∞) ≤ (z_reg⁻¹) ^ m₁ * ∏ e : ι, (z e) ^ (r e) := by
    let S_reg : Finset ι := Finset.univ.filter fun e : ι => e ∈ RegI ∧ 1 ≤ r e
    have hprod_ge : z_reg ^ m₁ ≤ ∏ e : ι, (z e) ^ (r e) := by
      have h1 : z_reg ^ m₁ ≤ z_reg ^ S_reg.card := pow_le_pow_right₀ hz_ge1 hm₁
      have h2 : z_reg ^ S_reg.card ≤ ∏ e ∈ S_reg, (z e) ^ (r e) := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod fun e he => ?_
        simp only [S_reg, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [z, he.1, ↓reduceIte]
        exact le_self_pow₀ hz_ge1 (by omega)
      have h3 : (∏ e ∈ S_reg, (z e) ^ (r e)) ≤ ∏ e : ι, (z e) ^ (r e) :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun e _ _ => one_le_pow₀ (hz_pos e)
      exact h1.trans (h2.trans h3)
    have hinv : (z_reg⁻¹) ^ m₁ * z_reg ^ m₁ = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one hz_ge1)) hz_ne_top, one_pow]
    calc (1 : ℝ≥0∞) = (z_reg⁻¹) ^ m₁ * z_reg ^ m₁ := hinv.symm
      _ ≤ (z_reg⁻¹) ^ m₁ * ∏ e : ι, (z e) ^ (r e) := mul_le_mul' le_rfl hprod_ge
  have hprod_comb :
      (∏ e : ι, (2 : ℝ≥0∞) ^ (r e)) * (∏ e : ι, (z e) ^ (r e)) *
        (∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) =
      ∏ e : ι, (4 * (z e * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [div_eq_mul_inv]
    rw [← mul_assoc, ← mul_pow, ← mul_pow]
    congr 2
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4]
    ring
  rw [hpow2]
  have hrew1 : 2 * (2 : ℝ≥0∞) ^ D_card * (∏ e : ι, (2 : ℝ≥0∞) ^ (r e)) *
      ((∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) * I_kept) =
      (2 * (2 : ℝ≥0∞) ^ D_card * I_kept * 1) *
      ((∏ e : ι, (2 : ℝ≥0∞) ^ (r e)) *
        (∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞))) := by ring
  have hrew2 : 2 * (2 : ℝ≥0∞) ^ D_card * I_kept * ((z_reg⁻¹) ^ m₁ * ∏ e : ι, (z e) ^ (r e)) *
      ((∏ e : ι, (2 : ℝ≥0∞) ^ (r e)) *
        (∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞))) =
      2 * (2 : ℝ≥0∞) ^ D_card * (z_reg⁻¹) ^ m₁ * I_kept *
      ((∏ e : ι, (2 : ℝ≥0∞) ^ (r e)) * (∏ e : ι, (z e) ^ (r e)) *
        (∏ e : ι, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞))) := by ring
  rw [hrew1]
  refine (mul_le_mul' (mul_le_mul' le_rfl hz_gain) le_rfl).trans ?_
  rw [hrew2, hprod_comb]

/-- **Full Exponential Summation Rule of Section 3.1** (`s:words`, lines 3095–3109):
For a nonempty finite edge support `D`, allowed predicates `AllowedE` and `AllowedR` (with every
allowed repetition vector `r` having at least `m₁` repeated regular edges), measurable kernels `k`,
centres `τ`, time `s ≥ 0`, finite moments `m_e = edgeMoment k τ s e`, and multipliers `z_reg ≥ 1`
on regular edges `Reg`: summing `2 ^ (l + 1) * edgeWordWeight k s E` over all allowed `r` and `E`
is bounded by
`2 * 2 ^ D.card * (∏ e ∈ D, ofReal (exp (4 * (z e * m_e).toReal))) * z_reg⁻¹ ^ m₁ *
  ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Icc 0 s) ∧ P t}, (∏ e, k e (t e)) * ofReal (sortedKeptGapProd D t)`! -/
theorem summation_rule_lintegral
    (D : Finset (Sym2 V)) (Reg : Set (Sym2 V)) (m₁ : ℕ)
    (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (AllowedR : (D → ℕ) → Prop)
    (hAllowedR_m1 : ∀ r, AllowedR r →
      m₁ ≤ (Finset.univ.filter fun e : D => e.val ∈ Reg ∧ 1 ≤ r e).card)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (τ : Sym2 V → ℝ) (s : ℝ)
    (z_reg : ℝ≥0∞) (hz_ge1 : 1 ≤ z_reg) (hz_ne_top : z_reg ≠ ⊤)
    (hm_ne_top : ∀ e ∈ D, edgeMoment k τ s e ≠ ⊤)
    (P : (D → ℝ) → Prop) (hP_meas : MeasurableSet {t : D → ℝ | P t})
    (hP_realized : ∀ (r : D → ℕ) (E : Fin (D.card + ∑ e : D, r e) → Sym2 V)
      (K : D → Fin (D.card + ∑ e : D, r e)),
      AllowedR r → AllowedE E → IsValidRepConfig D r (D.card + ∑ e : D, r e) E K →
      ∀ t ∈ strictOrderedSimplex s (D.card + ∑ e : D, r e), t ∈ nearRegion D τ E K → P (t ∘ K)) :
    (∑' r : {r : D → ℕ // AllowedR r},
      fixedRepWeightedSum D AllowedE k s r.val) ≤
      2 * (2 : ℝ≥0∞) ^ D.card *
        (∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * edgeMoment k τ s e).toReal))) *
        (z_reg⁻¹) ^ m₁ *
        ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
          (∏ e : D, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D t) := by
  let I_kept : ℝ≥0∞ :=
    ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
      (∏ e : D, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D t)
  let RegD : Set D := {e : D | e.val ∈ Reg}
  let m_val : D → ℝ≥0∞ := fun e => edgeMoment k τ s e.val
  have hz_top : ∀ e : D, (if e ∈ RegD then z_reg else 1) ≠ ⊤ := fun e => by
    split_ifs <;> [exact hz_ne_top; exact ENNReal.one_ne_top]
  let term : (D → ℕ) → ℝ≥0∞ := fun r =>
    2 * (2 : ℝ≥0∞) ^ D.card * (z_reg⁻¹) ^ m₁ * I_kept *
      ∏ e : D, (4 * ((if e ∈ RegD then z_reg else 1) * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞)
  -- Step 1: Bound each `r`-term via `summation_rule_fixed_reps` + `summation_rule_term_algebra`
  have hterm : ∀ r : {r : D → ℕ // AllowedR r},
      fixedRepWeightedSum D AllowedE k s r.val ≤ term r.val := by
    intro ⟨r, hr⟩
    unfold fixedRepWeightedSum
    dsimp only [term]
    have hfix := summation_rule_fixed_reps D AllowedE r (D.card + ∑ e : D, r e) k hk τ s P hP_meas
      (fun E K hAE hvalid t ht hnear => hP_realized r E K hr hAE hvalid t ht hnear)
    have hm₁_D : m₁ ≤ (Finset.univ.filter fun e : D => e ∈ RegD ∧ 1 ≤ r e).card := by
      convert hAllowedR_m1 r hr using 2
    have halg := summation_rule_term_algebra D.card m₁ RegD r z_reg hz_ge1 hz_ne_top
      hm₁_D m_val I_kept
    exact (mul_le_mul' le_rfl hfix).trans halg
  -- Step 2: Sum over all `r : D → ℕ` and apply `ennreal_tsum_pi_prod` + `ennreal_tsum_pow_div_factorial`
  have htsum_prod :
      (∑' r : D → ℕ,
        ∏ e : D, (4 * ((if e ∈ RegD then z_reg else 1) * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞)) =
      ∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * edgeMoment k τ s e).toReal)) := by
    rw [ennreal_tsum_pi_prod (fun (e : D) (m : ℕ) =>
      (4 * ((if e ∈ RegD then z_reg else 1) * m_val e)) ^ m / (m.factorial : ℝ≥0∞))]
    refine Finset.prod_bij (fun (e : D) _ => e.val)
      (fun e _ => e.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ => ?_)
    have hne_top : 4 * ((if e ∈ RegD then z_reg else 1) * m_val e) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (hz_top e) (hm_ne_top e.val e.2))
    rw [ennreal_tsum_pow_div_factorial hne_top, ENNReal.toReal_mul]
    simp [RegD, m_val]
  have h1 : (∑' r : {r : D → ℕ // AllowedR r}, fixedRepWeightedSum D AllowedE k s r.val) ≤
      ∑' r : {r : D → ℕ // AllowedR r}, term r.val := tsum_le_tsum hterm
  have h2 : (∑' r : {r : D → ℕ // AllowedR r}, term r.val) ≤ ∑' r : D → ℕ, term r :=
    tsum_comp_le_tsum_of_injective Subtype.val_injective term
  have h3 : (∑' r : D → ℕ, term r) =
      2 * (2 : ℝ≥0∞) ^ D.card *
        (∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * edgeMoment k τ s e).toReal))) *
        (z_reg⁻¹) ^ m₁ * I_kept := by
    dsimp only [term]
    rw [ENNReal.tsum_mul_left, htsum_prod]
    set A : ℝ≥0∞ := 2 * (2 : ℝ≥0∞) ^ D.card
    set B : ℝ≥0∞ := (z_reg⁻¹) ^ m₁
    set C : ℝ≥0∞ := ∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * edgeMoment k τ s e).toReal))
    rw [mul_assoc (A * B) I_kept C, mul_comm I_kept C, ← mul_assoc (A * B) C I_kept,
      mul_assoc A B C, mul_comm B C, ← mul_assoc A C B]
  exact (h1.trans h2).trans_eq h3

end SummationRule

end Section3
end CoulombR3

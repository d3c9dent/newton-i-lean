import CoulombR3.Section3.ExternalBounds
open SimpleGraph Set MeasureTheory
open scoped Classical ENNReal
namespace CoulombR3.Section3.Exterior
open Section2
noncomputable section
variable {V : Type} [Fintype V]
abbrev FullWalk (V : Type) (l : ℕ) := ForceWalk (⊤ : SimpleGraph V) l

def start (i : V) : FullWalk V 0 where
  verts := fun _ => i
  edges := Fin.elim0
  hmem := fun j => j.elim0
  hstart := fun j => j.elim0
  hend := fun j => j.elim0

variable {l : ℕ}
def step (W : FullWalk V l) (j : V) (h : W.verts 0 ≠ j) (b : Bool) : FullWalk V (l+1) where
  verts := Fin.cons (if b then j else W.verts 0) W.verts
  edges := Fin.cons s(W.verts 0,j) W.edges
  hmem := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using h
    | succ i => simpa using W.hmem i
  hstart := by
    intro i
    cases i using Fin.cases with
    | zero => cases b <;> simp
    | succ i => rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]; exact W.hstart i
  hend := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using W.hend i

omit [Fintype V] in
lemma step_edges (W : FullWalk V l) (j : V) (h : W.verts 0 ≠ j) (b : Bool) :
    (step W j h b).support.edgeSet = insert s(W.verts 0,j) W.support.edgeSet := by
  rw [ForceWalk.support_edgeSet,ForceWalk.support_edgeSet]
  exact Fin.range_cons ..

omit [Fintype V] in
lemma step_verts (W : FullWalk V l) (j : V) (h : W.verts 0 ≠ j) (b : Bool) :
    W.support.verts ⊆ (step W j h b).support.verts := by
  rintro v ⟨i,hi⟩
  exact ⟨i.succ, by simpa [step] using hi⟩

lemma step_rank (F : Finset (Sym2 V)) (H : (⊤ : SimpleGraph V).Subgraph) (W : FullWalk V l) (j : V)
    (h : W.verts 0 ≠ j) (b : Bool) :
    exteriorRank F (H ⊔ (step W j h b).support) ≤ exteriorRank F (H ⊔ W.support) + 2 := by
  let A := H ⊔ W.support
  let D := H ⊔ (step W j h b).support
  have e : D.edgeSet = insert s(W.verts 0,j) A.edgeSet := by
    simp [A,D,Subgraph.edgeSet_sup,step_edges,Set.union_insert]
  have v : A.verts ⊆ D.verts := Set.union_subset_union (Set.Subset.refl _) (step_verts W j h b)
  have d : D.edgeSet ∩ (F : Set (Sym2 V)) ⊆ insert s(W.verts 0,j) (A.edgeSet ∩ (F : Set (Sym2 V))) := by
    rw [e]
    grind
  have a := Set.ncard_le_ncard v (Set.toFinite _)
  have q := (Set.ncard_le_ncard d (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  have t : D.edgeSet.ncard ≤ A.edgeSet.ncard+1 := by rw [e]; exact Set.ncard_insert_le _ _
  change exteriorRank F D ≤ exteriorRank F A + 2
  unfold exteriorRank
  omega


def repeats (reg : Set (Sym2 V)) (W : FullWalk V l) :=
  (Set.toFinite W.support.edgeSet).toFinset.filter fun e =>
    e ∈ reg ∧ 2 ≤ (Finset.univ.filter fun i => W.edges i = e).card

lemma step_repeat (reg : Set (Sym2 V)) (W : FullWalk V l) (j : V)
    (h : W.verts 0 ≠ j) (b : Bool) :
    (repeats reg (step W j h b)).card ≤ (repeats reg W).card + 1 := by
  apply le_trans _ (Finset.card_insert_le s(W.verts 0,j) (repeats reg W))
  apply Finset.card_le_card
  intro e he
  simp only [repeats,Finset.mem_filter,Set.Finite.mem_toFinset,step_edges,Set.mem_insert_iff] at he
  by_cases eq : e = s(W.verts 0,j)
  · exact Finset.mem_insert.mpr (Or.inl eq)
  apply Finset.mem_insert_of_mem
  refine Finset.mem_filter.mpr ⟨by simpa using he.1.resolve_left eq, he.2.1, ?_⟩
  have q := he.2.2
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ] at q
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simpa [step, Ne.symm eq] using q

structure Rules (V : Type) where
  H : (⊤ : SimpleGraph V).Subgraph
  F : Finset (Sym2 V)
  reg : Set (Sym2 V)
  n : ℕ
  M : ℕ
  K : ℕ
  g : ℕ
  δ : ℝ

def stop (r : Rules V) (ret : Bool) (W : FullWalk V l) : Prop :=
  r.n ≤ W.support.edgeSet.ncard ∨ r.M ≤ (repeats r.reg W).card ∨
  (if ret then rankThreshold r.K r.δ (exteriorRank r.F (r.H ⊔ W.support)) ≤ -60
   else r.g ≤ exteriorRank r.F W.support)

abbrev Signal (V : Type) := V → ℝ → ℝ≥0∞
abbrev Kernel (V : Type) := Sym2 V → ℝ → ℝ≥0∞

def equation (r : Rules V) (k : Kernel V) (s : ℝ) (X : Signal V) : Prop :=
  ∀ i, i ∉ r.H.verts → ∀ t ∈ Icc (0:ℝ) s,
    X i t = ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) *
      ∑ j : V, if i = j then 0 else k s(i,j) u * (X i u + X j u)

def backward (r : Rules V) (ret : Bool) (k : Kernel V) (X : Signal V) :
    ℕ → {l : ℕ} → FullWalk V l → ℝ → ℝ≥0∞
  | 0, _, W, t => X (W.verts 0) t
  | d+1, _, W, t =>
    if stop r ret W then X (W.verts 0) t else
    if W.verts 0 ∈ r.H.verts then X (W.verts 0) t else
    ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) *
      ∑ j : V, if h : W.verts 0 = j then 0 else k s(W.verts 0,j) u *
        (backward r ret k X d (step W j h false) u + backward r ret k X d (step W j h true) u)

theorem backward_eq {r : Rules V} {k : Kernel V} {X : Signal V} {s : ℝ}
    (eq : equation r k s X) (ret : Bool) (d : ℕ) (W : FullWalk V l) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :
    backward r ret k X d W t = X (W.verts 0) t := by
  induction d generalizing l t with
  | zero => rfl
  | succ d ih =>
    rw [backward]
    split
    · rfl
    split
    · rfl
    next a =>
      rw [eq _ a t ht]
      apply setLIntegral_congr_fun measurableSet_Icc
      intro u hu
      have us : u ∈ Icc (0:ℝ) s := ⟨hu.1,hu.2.trans ht.2⟩
      dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases b : W.verts 0 = j
      · simp [b]
      simp only [b, ↓reduceDIte, ↓reduceIte, ih _ u us]
      simp [step]

def returned (r : Rules V) (k : Kernel V) (X : Signal V) (s : ℝ) :=
  ∫⁻ t in Icc (0:ℝ) s, ∑ i : V, if i ∈ r.H.verts then
    ∑ j : V, if j ∈ r.H.verts then 0 else k s(i,j) t * X j t else 0

theorem return_backward {r : Rules V} {k : Kernel V} {X : Signal V} {s : ℝ}
    (eq : equation r k s X) (d : ℕ) :
    returned r k X s = ∫⁻ t in Icc (0:ℝ) s, ∑ i : V, if a : i ∈ r.H.verts then
      ∑ j : V, if b : j ∈ r.H.verts then 0 else k s(i,j) t *
        backward r true k X d (step (start i) j (show i ≠ j from fun e => b (e ▸ a)) true) t
      else 0 := by
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : i ∈ r.H.verts
  · simp only [a, ↓reduceIte, ↓reduceDIte]
    apply Finset.sum_congr rfl
    intro j _
    by_cases b : j ∈ r.H.verts
    · simp [b]
    simp [b, backward_eq eq true d _ t ht, step]
  simp [a]

theorem stop_bounds (r : Rules V) (ret : Bool) (W : FullWalk V l) (live : ¬stop r ret W)
    (j : V) (h : W.verts 0 ≠ j) (b : Bool)
    (hk : 10 ≤ r.K) (hd : 0 < r.δ) (hu : r.δ < 1/10)
    (g : r.g = firstRank (K:=r.K) (by omega) r.δ (-30)) :
    let Z := step W j h b
    let R := firstRank (K:=r.K) (by omega) r.δ (-64)
    Z.support.edgeSet.ncard ≤ r.n ∧ (repeats r.reg Z).card ≤ r.M ∧
    exteriorRank r.F ((if ret then r.H else ⊥) ⊔ Z.support) ≤ R := by
  intro Z R
  unfold stop at live
  push Not at live
  have e : Z.support.edgeSet.ncard ≤ W.support.edgeSet.ncard + 1 := by
    unfold Z
    rw [step_edges]
    exact Set.ncard_insert_le _ _
  refine ⟨e.trans live.1, (step_repeat _ _ _ _ _).trans live.2.1, ?_⟩
  apply (step_rank r.F _ W j h b).trans
  have q := live.2.2
  cases ret
  · simp at q ⊢
    obtain ⟨_,_,gr⟩ := rank_range29 hk hd hu
    unfold R
    rw [g] at q
    omega
  · simp at q ⊢
    let a := exteriorRank r.F (r.H ⊔ W.support)
    have le (i : ℕ) : rankThreshold r.K r.δ i - rankThreshold r.K r.δ (i+1) ≤ 1 :=
      (rank_step29 hk hd hu i).2.trans ((div_le_iff₀ (by exact_mod_cast (show 0 < r.K by omega) :
        (0:ℝ) < r.K)).mpr (by have : (10:ℝ) ≤ r.K := by exact_mod_cast hk
                              linarith))
    have anti : StrictAnti (rankThreshold r.K r.δ) := strictAnti_nat_of_succ_lt
      fun i => sub_pos.mp (rank_step29 hk hd hu i).1
    have rr : rankThreshold r.K r.δ R ≤ -64 := (first_spec _ _ _).1
    change a+2 ≤ R
    change -60 < rankThreshold r.K r.δ a at q
    by_contra! bad
    have z := anti bad
    linarith [le a,le (a+1)]

open Filter Topology

lemma signal_bound {r : Rules V} {k : Kernel V} {X : Signal V} {s : ℝ}
    (eq : equation r k s X) (hs : 0 ≤ s)
    (finite : ∀ i, X i s ≠ ⊤) (inside : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ 1) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal Y := by
  let Y := 1 + ∑ i, X i s
  have yf : Y ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.sum_ne_top.mpr fun i _ => finite i⟩
  refine ⟨Y.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro i t ht
  rw [ENNReal.ofReal_toReal yf]
  by_cases h : i ∈ r.H.verts
  · exact (inside i h t ht).trans le_self_add
  have is : X i s ≤ Y := (Finset.single_le_sum (f:=fun j => X j s)
    (fun j _ => bot_le) (Finset.mem_univ i)).trans le_add_self
  apply le_trans _ is
  rw [eq i h t ht, eq i h s ⟨hs,le_rfl⟩]
  apply le_trans _ (lintegral_mono_set (Icc_subset_Icc_right ht.2))
  apply lintegral_mono
  intro u
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (sub_le_sub ht.2 le_rfl)) _

def tail (A Y : ℝ) (d : ℕ) (t : ℝ) := ENNReal.ofReal (Y * ((A*t)^d / d.factorial))

lemma tail_step {A Y t : ℝ} (ha : 0 ≤ A) (hy : 0 ≤ Y) (ht : 0 ≤ t) (d : ℕ) :
    (∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal A * tail A Y d u) = tail A Y (d+1) t := by
  let c := A * Y * A^d / d.factorial
  have hc : 0 ≤ c := by unfold c; positivity
  have eq (u : ℝ) : ENNReal.ofReal A * tail A Y d u = ENNReal.ofReal (c * u^d) := by
    unfold tail c
    rw [← ENNReal.ofReal_mul ha,mul_pow]
    congr 1
    ring
  simp_rw [eq]
  have hi : IntegrableOn (fun u : ℝ => c*u^d) (Icc 0 t) := (by fun_prop : Continuous
    (fun u : ℝ => c*u^d)).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Icc).mono
    (fun u hu => mul_nonneg hc (pow_nonneg hu.1 _))), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul, integral_pow]
  unfold tail c
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_pow, pow_succ]
  congr 1
  field_simp

def stopped (r : Rules V) (ret : Bool) (k : Kernel V) (Y : ℝ) :
    ℕ → {l : ℕ} → FullWalk V l → ℝ → ℝ≥0∞
  | 0, _, _, _ => 0
  | d+1, _, W, t =>
    if stop r ret W then ENNReal.ofReal Y else
    if W.verts 0 ∈ r.H.verts then 1 else
    ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) *
      ∑ j : V, if h : W.verts 0 = j then 0 else k s(W.verts 0,j) u *
        (stopped r ret k Y d (step W j h false) u + stopped r ret k Y d (step W j h true) u)


set_option maxHeartbeats 1200000
theorem stopped_bound {r : Rules V} {k : Kernel V} {X : Signal V} {s Y L : ℝ}
    (eq : equation r k s X) (hs : s ≤ 1) (hy : 0 ≤ Y) (hl : 0 ≤ L)
    (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L)
    (xy : ∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal Y)
    (inside : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ 1)
    (ret : Bool) (d : ℕ) (W : FullWalk V l) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :
    X (W.verts 0) t ≤ stopped r ret k Y d W t + tail (Fintype.card V * L * 2) Y d t := by
  let A := (Fintype.card V : ℝ) * L * 2
  have ha : 0 ≤ A := by unfold A; positivity
  induction d generalizing l t with
  | zero => simpa [stopped,tail] using xy (W.verts 0) t ht
  | succ d ih =>
    rw [stopped]
    split
    · exact (xy _ t ht).trans le_self_add
    split
    · exact (inside _ (by assumption) t ht).trans le_self_add
    next out =>
      rw [eq _ out t ht, ← tail_step ha hy ht.1, ← lintegral_add_right _ (by unfold tail; fun_prop)]
      apply setLIntegral_mono' measurableSet_Icc
      intro u h
      have us : u ∈ Icc (0:ℝ) s := ⟨h.1,h.2.trans ht.2⟩
      let q := tail A Y d u
      have cost : ENNReal.ofReal A * q =
          ∑ _i : V, ENNReal.ofReal L * (q + q) := by
        unfold A
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        norm_num
        ring
      have gap : ENNReal.ofReal (t-u) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [h.1,ht.2])
      rw [cost, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases e : W.verts 0 = j
      · simp [e]
      simp only [e, ↓reduceIte, ↓reduceDIte]
      have a := ih (step W j e false) u us
      have b := ih (step W j e true) u us
      simp only [step, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte] at a b
      apply le_trans (mul_le_mul_right (mul_le_mul_right (add_le_add a b) _) _)
      rw [add_add_add_comm, mul_add, mul_add]
      apply add_le_add le_rfl
      exact (mul_le_mul_left gap _).trans (by rw [one_mul]; exact mul_le_mul_left (kx _ u us) _)

theorem stopped_sup {r : Rules V} {k : Kernel V} {X : Signal V} {s Y L : ℝ}
    (eq : equation r k s X) (hs : s ≤ 1) (hy : 0 ≤ Y) (hl : 0 ≤ L)
    (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L)
    (xy : ∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal Y)
    (inside : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ 1)
    (ret : Bool) (W : FullWalk V l) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :
    X (W.verts 0) t ≤ ⨆ d, stopped r ret k Y d W t := by
  let A := (Fintype.card V : ℝ) * L * 2
  have lim : Tendsto (fun d => tail A Y d t) atTop (𝓝 0) := by
    simpa [tail] using ENNReal.tendsto_ofReal
      ((FloorSemiring.tendsto_pow_div_factorial_atTop (A*t)).const_mul Y)
  let U := ⨆ d, stopped r ret k Y d W t
  have h : Tendsto (fun d => U + tail A Y d t) atTop (𝓝 U) := by
    simpa using lim.const_add U
  exact ge_of_tendsto h (Eventually.of_forall fun d =>
    (stopped_bound eq hs hy hl kx xy inside ret d W t ht).trans
      (add_le_add (le_iSup (fun n => stopped r ret k Y n W t) d) le_rfl))

open Section1 Section2.Repeat Section2.Sync

theorem physical_bounded {n : ℕ} {P Q : GroupSystem n} {B : ExtendedBackground}
    {p : LocalTestParams} {β γ C A c : ℝ} (hn : 3 ≤ n)
    (hp : Prefix B p β γ C A c P) (hq : Prefix B p β γ C A c Q) :
    let f := labels hn (prefix_info hp).1
    let g := labels hn (prefix_info hq).1
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e u, u ∈ Icc (0:ℝ) (min P.t₁ Q.t₁) → kernels f g e u ≤ ENNReal.ofReal L := by
  intro f g
  let s := min P.t₁ Q.t₁
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let a := fun e t => secantKernel 2 n (radius (f e) t) (radius (g e) t)
  have b (e) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc (0:ℝ) s, a e u ≤ M := by
    have con : ContinuousOn (a e) (Icc 0 s) := Repeat.continuous np
      (regular (f e) (prefix_info hp).2.1 (min_le_left ..))
      (regular (g e) (prefix_info hq).2.1 (min_le_right ..)) 2
    obtain ⟨M,h⟩ := isCompact_Icc.bddAbove_image con
    exact ⟨max 0 M,le_max_left ..,fun u hu => (h (mem_image_of_mem _ hu)).trans (le_max_right ..)⟩
  choose M pos bd using b
  refine ⟨∑ e, M e,Finset.sum_nonneg fun e _ => pos e,?_⟩
  intro e u h
  unfold kernels wordKernel
  rw [Set.indicator_of_mem h]
  exact ENNReal.ofReal_le_ofReal ((bd e u h).trans
    (Finset.single_le_sum (f:=M) (fun i _ => pos i) (Finset.mem_univ _)))

def returnCost (r : Rules V) (k : Kernel V) (Y s : ℝ) :=
  ∫⁻ t in Icc (0:ℝ) s, ∑ i : V, if a : i ∈ r.H.verts then
    ∑ j : V, if b : j ∈ r.H.verts then 0 else k s(i,j) t *
      (⨆ d, stopped r true k Y d (step (start i) j (show i ≠ j from fun e => b (e ▸ a)) true) t)
    else 0

theorem physical_expansion {n : ℕ} {P Q : GroupSystem n} {B : ExtendedBackground}
    {p : LocalTestParams} {β γ C A c : ℝ} (hn : 3 ≤ n)
    (hp : Prefix B p β γ C A c P) (hq : Prefix B p β γ C A c Q)
    (r : Rules (Fin n)) (X : Signal (Fin n)) :
    let k := kernels (labels hn (prefix_info hp).1) (labels hn (prefix_info hq).1)
    let s := min P.t₁ Q.t₁
    equation r k s X → (∀ i, X i s ≠ ⊤) →
    (∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ 1) →
    ∃ Y : ℝ, 1 ≤ Y ∧ (∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal Y) ∧
      (∀ U : ℝ, 1 ≤ U → (∀ i t, t ∈ Icc (0:ℝ) s →
        (⨆ d, stopped r false k Y d (start i) t) ≤ ENNReal.ofReal U) → Y ≤ U) ∧
      returned r k X s ≤ returnCost r k Y s := by
  intro k s eq finite inside
  have hs : 0 ≤ s := le_min (prefix_info hp).2.2.1 (prefix_info hq).2.2.1
  have su : s ≤ 1 := (min_le_left ..).trans ((prefix_info hp).2.2.2.trans B.hT_le_one)
  obtain ⟨L,hl,kx⟩ := physical_bounded hn hp hq
  obtain ⟨Z,_,z⟩ := signal_bound eq hs finite inside
  let T := max 1 (⨆ i, ⨆ t, ⨆ (_ : t ∈ Icc (0:ℝ) s), X i t)
  have tf : T ≠ ⊤ := ne_of_lt (max_lt (by simp) ((iSup_le fun i => iSup_le fun t =>
    iSup_le fun h => z i t h).trans_lt ENNReal.ofReal_lt_top))
  let Y := T.toReal
  have yp : 1 ≤ Y := by simpa [Y] using ENNReal.toReal_mono tf (show 1 ≤ T from le_max_left ..)
  have xy (i t) (h : t ∈ Icc (0:ℝ) s) : X i t ≤ ENNReal.ofReal Y := by
    unfold Y
    rw [ENNReal.ofReal_toReal tf]
    exact le_trans (le_iSup_of_le i (le_iSup_of_le t (le_iSup (fun _ : t ∈ Icc (0:ℝ) s => X i t) h))) (le_max_right ..)
  have b {d : ℕ} (ret : Bool) (W : FullWalk (Fin n) d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :=
    stopped_sup eq su (show 0 ≤ Y by linarith) hl kx xy inside ret W t ht
  refine ⟨Y,yp,xy,?_,?_⟩
  · intro U up cost
    have a : T ≤ ENNReal.ofReal U := max_le (by simpa using ENNReal.ofReal_le_ofReal up)
      (iSup_le fun i => iSup_le fun t => iSup_le fun h =>
        (b false (start i) t h).trans (cost i t h))
    simpa [Y,ENNReal.toReal_ofReal (show 0 ≤ U by linarith)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top a
  · apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    apply Finset.sum_le_sum
    intro i _
    by_cases a : i ∈ r.H.verts
    · simp only [a, ↓reduceIte, ↓reduceDIte]
      apply Finset.sum_le_sum
      intro j _
      by_cases d : j ∈ r.H.verts
      · simp [d]
      simp only [d, ↓reduceIte, ↓reduceDIte]
      exact mul_le_mul_right (b true (step (start i) j (show i ≠ j from fun e => d (e ▸ a)) true) t ht) _
    simp [a]

/-- The numerical conclusion after charging the two stopped expansions.
The two inequalities in 'costs' concern the recursively defined positive
integrals only. They do not mention the solution. -/
theorem absorb_stopped {δ ε α σ : ℝ} (hd : δ < 1/10) (he : 0 < ε)
    (hs : ε < min α σ / 100) (hu : min α σ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {P Q : GroupSystem n} {B : ExtendedBackground}
    {p : LocalTestParams} {β γ C A c : ℝ} (hn : 3 ≤ n)
    (hp : Prefix B p β γ C A c P) (hq : Prefix B p β γ C A c Q)
    (r : Rules (Fin n)) (X : Signal (Fin n)),
    let k := kernels (labels hn (prefix_info hp).1) (labels hn (prefix_info hq).1)
    let s := min P.t₁ Q.t₁
    let N := (n:ℝ)
    equation r k s X → (∀ i, X i s ≠ ⊤) →
    (∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ 1) →
    (∀ Y : ℝ, 1 ≤ Y →
      (∀ i t, t ∈ Icc (0:ℝ) s → ∀ d, stopped r false k Y d (start i) t ≤
        ENNReal.ofReal (N^(1+δ+3*ε) + N^(-15:ℝ)*Y)) ∧
      returnCost r k Y s ≤ ENNReal.ofReal (N^(4*ε-min α σ) + N^(-15:ℝ)*Y)) →
    (∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal (N^2)) ∧
    returned r k X s ≤ ENNReal.ofReal (N^(-min α σ/2)) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (exterior_absorption hd he hs hu)]
    with n abs
  intro P Q B p β γ C A c hn hp hq r X k s N eq finite inside costs
  obtain ⟨Y,yp,xy,least,ret⟩ := physical_expansion hn hp hq r X eq finite inside
  obtain ⟨a,b⟩ := costs Y yp
  have np : 0 < N := by unfold N; exact_mod_cast (by omega : 0 < n)
  have y0 : 0 ≤ Y := by linarith
  have bound : Y ≤ 1 + N^(1+δ+3*ε) + N^(-15:ℝ)*Y := by
    apply least
    · have q : 0 ≤ N^(1+δ+3*ε) := by positivity
      have z : 0 ≤ N^(-15:ℝ)*Y := by positivity
      linarith
    intro i t ht
    apply iSup_le
    intro d
    exact (a i t ht d).trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨u,v⟩ := abs Y (N^(4*ε-min α σ) + N^(-15:ℝ)*Y) y0 bound le_rfl
  rw [Real.rpow_two] at u
  exact ⟨fun i t h => (xy i t h).trans (ENNReal.ofReal_le_ofReal u),
    ret.trans (b.trans (ENNReal.ofReal_le_ofReal v))⟩

end
end CoulombR3.Section3.Exterior


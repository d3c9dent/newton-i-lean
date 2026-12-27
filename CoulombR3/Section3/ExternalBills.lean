import CoulombR3.Section3.ExternalCharge
open SimpleGraph Set MeasureTheory
open scoped Classical ENNReal
namespace CoulombR3.Section3.Exterior
open Section2 Section2.Sync Section2.Reduction.Blocks
noncomputable section
variable {V : Type} [Fintype V] {l : ℕ}
set_option maxHeartbeats 1000000
abbrev Support (V : Type) := (⊤ : SimpleGraph V).Subgraph

lemma null_le (F : Finset (Sym2 V)) (D : Support V) (con : D.Connected) :
    graphNullity D.spanningCoe ≤ exteriorRank F D := by
  let w := fun _ : Sym2 V => (0:ℝ)
  have ac := embed_acyclic (kruskalForest w D) [] (by simpa using kruskalForest_isAcyclic w D)
  simp only [List.map_nil,List.not_mem_nil,Set.ofPred_false,deleteEdges_empty] at ac
  have t := rank_drop_bound D.spanningCoe _ ac
  rw [Subgraph.edgeSet_spanningCoe,Subgraph.edgeSet_spanningCoe] at t
  have eq : subgraphAbove w D (-1) = D := by
    refine Subgraph.ext rfl ?_
    funext i j
    simp [subgraphAbove,w]
  have e := kruskalForest_chords_above_ncard w D (-1)
  unfold cycleRankAbove at e
  rw [eq] at e
  apply t.trans
  rw [e,graphNullity,coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr con.coe,
    Nat.card_coe_set_eq]
  unfold exteriorRank
  omega

def supports (r : Rules V) (ret : Bool) (R : ℕ) :=
  Finset.univ.filter fun D : Support V => D.Connected ∧ D.edgeSet.Nonempty ∧
    D.edgeSet.ncard ≤ r.n ∧ base r ret + jump r ret D ≤ R ∧
    (ret = true → Disjoint r.H.edgeSet D.edgeSet ∧ (r.H.verts ∩ D.verts).Nonempty)

lemma support_mem {r : Rules V} {ret : Bool} {R : ℕ} (q : Ready r R)
    {W : FullWalk V (l+1)} (h : Reached r ret W) : W.support ∈ supports r ret R := by
  obtain ⟨a,_,b⟩ := reached_bounds q h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,W.support_connected (by omega),?_,a,b,?_⟩
  · rw [ForceWalk.support_edgeSet]
    exact ⟨_,mem_range_self (0 : Fin (l+1))⟩
  · intro e
    subst ret
    have t := return_trace h
    exact ⟨t.2,_,t.1.1,W.mem_support_verts_of_vert (by omega) _⟩

lemma support_rank {r : Rules V} {ret : Bool} {R : ℕ} {D : Support V}
    (m : D ∈ supports r ret R) : graphNullity D.spanningCoe ≤ R := by
  obtain ⟨c,_,_,h,b⟩ := (Finset.mem_filter.mp m).2
  apply (null_le r.F D c).trans
  cases ret
  · simpa [base,jump] using h
  have p := (Set.ncard_pos (s:=r.H.verts ∩ D.verts)).mpr (b rfl).2
  simp [jump] at h
  omega

def hard (r : Rules V) (ret : Bool) (D : Support V) : Prop :=
  r.n ≤ D.edgeSet.ncard ∨
    if ret then rankThreshold r.K r.δ (base r ret + jump r ret D) ≤ -60
    else r.g ≤ jump r ret D

def need (r : Rules V) (ret : Bool) (D : Support V) : ℕ :=
  if ¬ hard r ret D ∧ ret = true ∧ jump r ret D = 0 then 1 else 0

def fee (r : Rules V) (ret : Bool) (D : Support V) (Y : ℝ) : ℝ≥0∞ :=
  if hard r ret D then ENNReal.ofReal Y else 1

def terms (r : Rules V) (k : Kernel V) (s : ℝ) (D : Support V) (m l : ℕ) :=
  ∑ W ∈ AdmissibleWalks ⊤ D r.reg m r.M l, walkWeight k s W

lemma leaf_cover {r : Rules V} {ret : Bool} {R : ℕ} (q : Ready r R)
    {W : FullWalk V (l+1)} (h : Reached r ret W) (k : Kernel V) (s Y : ℝ) :
    leaf r ret k s Y W ≤
      (if W ∈ AdmissibleWalks ⊤ W.support r.reg (need r ret W.support) r.M (l+1)
        then walkWeight k s W * fee r ret W.support Y else 0) +
      (if W ∈ AdmissibleWalks ⊤ W.support r.reg r.M r.M (l+1)
        then walkWeight k s W * ENNReal.ofReal Y else 0) := by
  have bound := (reached_bounds q h).2.1
  have mem (m : ℕ) (a : m ≤ (repeats r.reg W).card) :
      W ∈ AdmissibleWalks ⊤ W.support r.reg m r.M (l+1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,a,bound⟩
  have st : stop r ret W ↔ hard r ret W.support ∨ r.M ≤ (repeats r.reg W).card := by
    have j := rank_jump h q.connected
    cases ret <;> simp [stop,hard,jump,base] at j ⊢ <;> grind
  unfold leaf
  by_cases a : hard r ret W.support
  · have n : need r ret W.support = 0 := by simp [need,a]
    rw [ite_eq_left (st.mpr (.inl a)),ite_eq_left (mem _ (n ▸ Nat.zero_le _)),fee,ite_eq_left a]
    exact le_self_add
  by_cases b : r.M ≤ (repeats r.reg W).card
  · rw [ite_eq_left (st.mpr (.inr b)),ite_eq_left (mem _ b)]
    exact le_add_self
  rw [ite_eq_right (mt st.mp (not_or.mpr ⟨a,b⟩))]
  by_cases c : W.verts 0 ∈ r.H.verts
  · have n : need r ret W.support ≤ (repeats r.reg W).card := by
      unfold need
      split
      next t =>
        obtain ⟨_,rfl,j⟩ := t
        exact zero_gain h c j q.regular
      exact Nat.zero_le _
    rw [ite_eq_left c,ite_eq_left (mem _ n),fee,ite_eq_right a]
    exact le_self_add
  simp [c]


def unitBill (r : Rules V) (k : Kernel V) (s : ℝ) (D : Support V) (m : ℕ)
    (W : FullWalk V l) (z : ℝ≥0∞) :=
  if W ∈ AdmissibleWalks ⊤ D r.reg m r.M l then walkWeight k s W * z else 0

lemma unit_sum (r : Rules V) (k : Kernel V) (s : ℝ) (D : Support V) (m : ℕ)
    (U : Finset (FullWalk V l)) (z : ℝ≥0∞) :
    ∑ W ∈ U, unitBill r k s D m W z ≤ terms r k s D m l * z := by
  unfold unitBill terms
  rw [← Finset.sum_filter, Finset.sum_mul]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun W h => (Finset.mem_filter.mp h).2) (fun _ _ _ => bot_le)

def invoice (r : Rules V) (ret : Bool) (k : Kernel V) (s Y : ℝ) (D : Support V) (n : ℕ) :=
  terms r k s D (need r ret D) n * fee r ret D Y +
    terms r k s D r.M n * ENNReal.ofReal Y

theorem invoice_layer {r : Rules V} {R : ℕ} (q : Ready r R) (ret : Bool) (k : Kernel V)
    (s Y : ℝ) (l : ℕ) :
    ∑ W ∈ frontier r ret l, leaf r ret k s Y W ≤
      ∑ D ∈ supports r ret R, invoice r ret k s Y D (l+1) := by
  let cost := fun (W : FullWalk V (l+1)) (D : Support V) =>
    unitBill r k s D (need r ret D) W (fee r ret D Y) +
    unitBill r k s D r.M W (ENNReal.ofReal Y)
  apply le_trans (b:=∑ W ∈ frontier r ret l, ∑ D ∈ supports r ret R, cost W D)
  · apply Finset.sum_le_sum
    intro W m
    have h := (Finset.mem_filter.mp m).2
    exact (leaf_cover q h k s Y).trans (Finset.single_le_sum (f:=cost W)
      (fun _ _ => bot_le) (support_mem q h))
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro D _
  unfold cost invoice
  rw [Finset.sum_add_distrib]
  exact add_le_add (unit_sum ..) (unit_sum ..)

def wordSum (r : Rules V) (k : Kernel V) (s : ℝ) (D : Support V) (m : ℕ) :=
  ∑' l, terms r k s D m l

theorem series_words {r : Rules V} {R : ℕ} (q : Ready r R) (ret : Bool) (k : Kernel V)
    (s Y : ℝ) :
    series r ret k s Y ≤ ∑ D ∈ supports r ret R,
      (wordSum r k s D (need r ret D) * fee r ret D Y + wordSum r k s D r.M * ENNReal.ofReal Y) := by
  let a := fun n => ∑ D ∈ supports r ret R, invoice r ret k s Y D n
  apply le_trans (b:=∑' n, a (n+1)) (tsum_le_tsum (invoice_layer q ret k s Y))
  have le : (∑' n, a (n+1)) ≤ ∑' n, a n := by
    rw [tsum_eq_zero_add' (f:=a) CompleteLattice.summable]
    exact le_add_self
  apply le.trans
  unfold a
  rw [Summable.tsum_finsetSum (f:=invoice r ret k s Y) (fun _ _ => CompleteLattice.summable)]
  apply Finset.sum_le_sum
  intro D _
  unfold invoice wordSum
  rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]

def slice (r : Rules V) (ret : Bool) (R n j : ℕ) :=
  (supports r ret R).filter fun D => D.edgeSet.ncard = n ∧ jump r ret D = j

def rankStop (r : Rules V) (ret : Bool) (j : ℕ) : Prop :=
  if ret then rankThreshold r.K r.δ (base r ret + j) ≤ -60 else r.g ≤ j

def limitHit (r : Rules V) (ret : Bool) (n j : ℕ) : Prop := r.n ≤ n ∨ rankStop r ret j

def minimum (r : Rules V) (ret : Bool) (n j : ℕ) :=
  if ¬ limitHit r ret n j ∧ ret = true ∧ j = 0 then 1 else 0

def massWords (r : Rules V) (ret : Bool) (R n j : ℕ) (k : Kernel V) (s : ℝ) (m : ℕ) :=
  ∑ D ∈ slice r ret R n j, wordSum r k s D m

def bill (r : Rules V) (ret : Bool) (R n j : ℕ) (k : Kernel V) (s Y : ℝ) :=
  massWords r ret R n j k s (minimum r ret n j) *
    (if limitHit r ret n j then ENNReal.ofReal Y else 1) +
  massWords r ret R n j k s r.M * ENNReal.ofReal Y

theorem buckets {r : Rules V} {R : ℕ} (q : Ready r R) (ret : Bool) (k : Kernel V)
    (s Y : ℝ) :
    series r ret k s Y ≤ ∑ n ∈ Finset.Icc 1 r.n, ∑ j ∈ Finset.range (R+1), bill r ret R n j k s Y := by
  let f := fun D => wordSum r k s D (need r ret D) * fee r ret D Y +
    wordSum r k s D r.M * ENNReal.ofReal Y
  have eq (n j : ℕ) : bill r ret R n j k s Y =
      ∑ D ∈ supports r ret R, if D.edgeSet.ncard = n ∧ jump r ret D = j then f D else 0 := by
    unfold bill massWords slice
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro D h
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp h).2
    subst n j
    rfl
  apply (series_words q ret k s Y).trans
  simp_rw [eq]
  conv_rhs =>
    arg 2
    ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s:=Finset.Icc 1 r.n)]
  apply Finset.sum_le_sum
  intro D h
  obtain ⟨_,ne,le,b,_⟩ := (Finset.mem_filter.mp h).2
  have p := (Set.ncard_pos (s:=D.edgeSet)).mpr ne
  apply le_trans _ (Finset.single_le_sum (fun _ _ => bot_le)
    (Finset.mem_Icc.mpr (show 1 ≤ D.edgeSet.ncard ∧ D.edgeSet.ncard ≤ r.n from ⟨p,le⟩)))
  apply le_trans _ (Finset.single_le_sum (fun _ _ => bot_le)
    (Finset.mem_range.mpr (show jump r ret D < R+1 by omega)))
  simp [f]

def rate (r : Rules V) (ret : Bool) (ε α : ℝ) (j : ℕ) :=
  if ret then if rankStop r ret j then ε-20 else 2*ε-α*j
  else ε + rankThreshold r.K r.δ j

def bulk (r : Rules V) (ret : Bool) (ε α σ : ℝ) :=
  if ret then 3*ε-min α σ else 1+r.δ+2*ε

lemma rates {r : Rules V} {R : ℕ} (q : Ready r R) (ret : Bool)
    {ε α σ : ℝ} (he : 0 < ε) (ha : 0 < α) (hs : 0 < σ) (hu : ε < 1)
    (hm : 40 ≤ (r.M:ℝ)*σ) (n j : ℕ) :
    let a := if r.n ≤ n then (-40:ℝ) else ε
    let b := rate r ret ε α j
    a+b-r.M*σ ≤ -17 ∧
    (limitHit r ret n j → a+b-(minimum r ret n j:ℝ)*σ ≤ -17) ∧
    (¬limitHit r ret n j → a+b-(minimum r ret n j:ℝ)*σ ≤ bulk r ret ε α σ) := by
  intro a b
  have anti : StrictAnti (rankThreshold r.K r.δ) := strictAnti_nat_of_succ_lt
    fun i => sub_pos.mp (rank_step29 q.hk q.hd q.hu i).1
  have top : rankThreshold r.K r.δ j ≤ 1+r.δ := by
    simpa [rankThreshold] using anti.antitone (Nat.zero_le j)
  have cut : r.g ≤ j → rankThreshold r.K r.δ j ≤ -30 := by
    intro hj
    apply (anti.antitone hj).trans
    rw [q.g]
    exact (first_spec _ _ _).1
  have bmax : b ≤ 2 + ε := by
    unfold b rate
    split
    · split
      · linarith
      · nlinarith [show 0 ≤ α*j by positivity]
    linarith [q.hu]
  have amax : a ≤ ε := by unfold a; split <;> linarith
  refine ⟨by linarith,?_,?_⟩
  · intro h
    have p : 0 ≤ (minimum r ret n j:ℝ)*σ := by positivity
    rcases h with z|z
    · have : a = -40 := ite_eq_left z
      linarith
    cases ret
    · simp [rankStop] at z
      simp [b,rate]
      linarith [cut z]
    simp only [b,rate,↓reduceIte,z]
    linarith
  · intro h
    have z : ¬rankStop r ret j := fun e => h (Or.inr e)
    have p : 0 ≤ (minimum r ret n j:ℝ)*σ := by positivity
    cases ret
    · simp [bulk,b,rate]
      linarith
    by_cases t : j = 0
    · subst j
      simp [b,rate,bulk,minimum,h,z]
      linarith [min_le_right α σ]
    have m : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    simp [b,rate,bulk,minimum,h,z,t]
    nlinarith [min_le_left α σ]

theorem bill_bound {r : Rules V} {R : ℕ} (q : Ready r R) (ret : Bool)
    {ε α σ N P Y : ℝ} (he : 0 < ε) (ha : 0 < α) (hs : 0 < σ) (hu : ε < 1)
    (hm : 40 ≤ (r.M:ℝ)*σ) (hn : 1 < N) (hp : 0 ≤ P) (hy : 1 ≤ Y)
    (n j : ℕ) (k : Kernel V) (s : ℝ)
    (pay : ∀ m : ℕ, massWords r ret R n j k s m ≤
      ENNReal.ofReal (P * N ^ ((if r.n ≤ n then (-40:ℝ) else ε) + rate r ret ε α j - m*σ))) :
    bill r ret R n j k s Y ≤ ENNReal.ofReal
      (P * (N ^ bulk r ret ε α σ + 2*N^(-17:ℝ)*Y)) := by
  have np : 0 < N := by linarith
  have yp : 0 ≤ Y := by linarith
  obtain ⟨m,h,b⟩ := rates q ret he ha hs hu hm n j
  have B := (pay r.M).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn.le m) hp))
  unfold bill
  by_cases t : limitHit r ret n j
  · rw [ite_eq_left t]
    have A := (pay _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn.le (h t)) hp))
    apply le_trans (add_le_add (mul_le_mul_left A _) (mul_le_mul_left B _))
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [show 0 ≤ P*N^bulk r ret ε α σ by positivity]
  rw [ite_eq_right t,mul_one]
  have A := (pay _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn.le (b t)) hp))
  apply le_trans (add_le_add A (mul_le_mul_left B _))
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [show 0 ≤ P*N^(-17:ℝ)*Y by positivity]

theorem mass_bound {r : Rules V} {R n j : ℕ} (ret : Bool) (k : Kernel V) (s : ℝ)
    {P C N A c T ε α σ : ℝ} (hn : 1 < N) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (ha : 0 ≤ A) (ht : 0 ≤ T) (m : ℕ) (f : Support V → ℝ)
    (ff : ∀ D, 0 ≤ f D)
    (word : ∀ D ∈ slice r ret R n j, wordSum r k s D m ≤
      ENNReal.ofReal (P * (C*A*Real.log N)^n * walkLn R n T * ((N^σ)⁻¹)^m * f D))
    (sum : ∑ D ∈ slice r ret R n j, f D ≤
      Real.exp (203*(n:ℝ)/c)*N^rate r ret ε α j)
    (fac : extWeightB R C 1 A (Real.log N) c T n ≤
      N^(if r.n ≤ n then (-40:ℝ) else ε)) :
    massWords r ret R n j k s m ≤
      ENNReal.ofReal (P * N ^ ((if r.n ≤ n then (-40:ℝ) else ε) + rate r ret ε α j - m*σ)) := by
  have np : 0 < N := by linarith
  have log := Real.log_pos hn
  have w := walkLn_nonneg R n ht
  unfold massWords
  apply le_trans (Finset.sum_le_sum word)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun D _ => by positivity [ff D]), ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_left sum (by positivity))
  have a := mul_le_mul_of_nonneg_left fac
    (show 0 ≤ P * N^rate r ret ε α j * ((N^σ)⁻¹)^m by positivity)
  unfold extWeightB at a
  rw [one_mul] at a
  rw [Real.rpow_sub np,Real.rpow_add np, mul_comm (m:ℝ) σ,Real.rpow_mul np.le,
    Real.rpow_natCast,div_eq_mul_inv _ ((N^σ)^m),inv_pow]
  convert a using 1 <;> ring

theorem series_bound {r : Rules V} {R : ℕ} (q : Ready r R) (ret : Bool)
    {ε α σ N P Y : ℝ} (he : 0 < ε) (ha : 0 < α) (hs : 0 < σ) (hu : ε < 1)
    (hm : 40 ≤ (r.M:ℝ)*σ) (hn : 2 ≤ N) (hp : 0 ≤ P) (hy : 1 ≤ Y)
    (count : (r.n:ℝ)*(R+1:ℝ)*P ≤ N^ε)
    (k : Kernel V) (s : ℝ)
    (pay : ∀ n ∈ Finset.Icc 1 r.n, ∀ j ∈ Finset.range (R+1), ∀ m : ℕ,
      massWords r ret R n j k s m ≤
      ENNReal.ofReal (P * N ^ ((if r.n ≤ n then (-40:ℝ) else ε) + rate r ret ε α j - m*σ))) :
    series r ret k s Y ≤ ENNReal.ofReal (N^(bulk r ret ε α σ + ε) + N^(-15:ℝ)*Y) := by
  have np : 0 < N := by linarith
  have yp : 0 ≤ Y := by linarith
  apply (buckets q ret k s Y).trans
  apply le_trans (Finset.sum_le_sum fun n h => Finset.sum_le_sum fun j v =>
    bill_bound q ret he ha hs hu hm (by linarith : 1 < N) hp hy n j k s (pay n h j v))
  simp only [Finset.sum_const,Finset.card_range,Nat.card_Icc,nsmul_eq_mul,
    Nat.add_sub_cancel]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [← mul_assoc,← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right count (by positivity))
  rw [mul_add,Real.rpow_add np, mul_comm (N^ε) (N^bulk r ret ε α σ)]
  apply add_le_add le_rfl
  have e := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ N) hu.le
  rw [Real.rpow_one] at e
  have u : N^(-15:ℝ) = N^2 * N^(-17:ℝ) := by
    rw [← Real.rpow_two,← Real.rpow_add np]; norm_num
  rw [u,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith : N^ε * 2 ≤ N^2) (by positivity)) yp

theorem stopped_costs {r : Rules V} {R : ℕ} (q : Ready r R)
    {ε α σ N P C A c T : ℝ} (he : 0 < ε) (ha : 0 < α) (hs : 0 < σ) (hu : ε < 1)
    (hm : 40 ≤ (r.M:ℝ)*σ) (hn : 2 ≤ N) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (ha0 : 0 ≤ A) (ht : 0 ≤ T) (count : (r.n:ℝ)*(R+1:ℝ)*P ≤ N^ε)
    (k : Kernel V) (s : ℝ) (su : s ≤ 1) (mk : ∀ e, Measurable (k e))
    (f g : Support V → ℝ) (ff : ∀ D, 0 ≤ f D) (gg : ∀ D, 0 ≤ g D)
    (word : ∀ D : Support V, D.Connected → D.edgeSet.Nonempty → D.edgeSet.ncard ≤ r.n →
      graphNullity D.spanningCoe ≤ R → ∀ m : ℕ, wordSum r k s D m ≤
      ENNReal.ofReal (P * (C*A*Real.log N)^D.edgeSet.ncard * walkLn R D.edgeSet.ncard T *
        ((N^σ)⁻¹)^m * Real.sqrt (f D * g D)))
    (sum : ∀ ret n j, n ∈ Finset.Icc 1 r.n → j ≤ R →
      let S := slice r ret R n j
      let z := Real.exp (203*(n:ℝ)/c)*N^rate r ret ε α j
      (∑ D ∈ S, f D) ≤ z ∧ (∑ D ∈ S, g D) ≤ z)
    (fac : ∀ n ∈ Finset.Icc 1 r.n, extWeightB R C 1 A (Real.log N) c T n ≤
      N^(if r.n ≤ n then (-40:ℝ) else ε)) (Y : ℝ) (hy : 1 ≤ Y) :
    (∀ i t, t ∈ Icc (0:ℝ) s → ∀ d, stopped r false k Y d (start i) t ≤
        ENNReal.ofReal (N^(1+r.δ+3*ε) + N^(-15:ℝ)*Y)) ∧
    returnCost r k Y s ≤ ENNReal.ofReal (N^(4*ε-min α σ) + N^(-15:ℝ)*Y) := by
  have general (ret : Bool) : series r ret k s Y ≤
      ENNReal.ofReal (N^(bulk r ret ε α σ + ε) + N^(-15:ℝ)*Y) := by
    apply series_bound q ret he ha hs hu hm hn hp hy count
    intro n ne j je m
    obtain ⟨a,b⟩ := sum ret n j ne (Nat.le_of_lt_succ (Finset.mem_range.mp je))
    refine mass_bound ret k s (by linarith : 1 < N) hp hc ha0 ht m _
      (fun D => Real.sqrt_nonneg _) ?_ (exterior_sqrt_sum _ f g ff gg a b) (fac n ne)
    intro D h
    obtain ⟨hD,e,_⟩ := Finset.mem_filter.mp h
    obtain ⟨con,ns,sz,_⟩ := (Finset.mem_filter.mp hD).2
    rw [← e]
    exact word D con ns sz (support_rank hD) m
  constructor
  · intro i t et d
    by_cases a : i ∈ r.H.verts
    · have u : 1 ≤ N^(1+r.δ+3*ε) + N^(-15:ℝ)*Y := by
        have := Real.one_le_rpow (by linarith : 1 ≤ N) (show 0 ≤ 1+r.δ+3*ε by linarith [q.hd])
        have : 0 ≤ N^(-15:ℝ)*Y := by positivity
        linarith
      cases d with
      | zero => exact bot_le
      | succ d =>
        rw [stopped,ite_eq_right (q.initial false i),ite_eq_left (show (start i).verts 0 ∈ r.H.verts from a)]
        simpa using ENNReal.ofReal_le_ofReal u
    apply (position_series r k mk s Y su d i a (q.initial false i) t et).trans
    simpa [bulk,show 1+r.δ+2*ε+ε=1+r.δ+3*ε by ring] using general false
  apply (return_series r k mk s Y).trans
  simpa [bulk,show 3*ε-min α σ+ε=4*ε-min α σ by ring] using general true

end
end CoulombR3.Section3.Exterior


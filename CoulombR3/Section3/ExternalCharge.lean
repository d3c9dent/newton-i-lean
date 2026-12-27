import CoulombR3.Section3.ExternalBackward
import CoulombR3.Section3.ExternalRatio
open SimpleGraph Set MeasureTheory
open scoped Classical ENNReal
namespace CoulombR3.Section3.Exterior
open Section2
noncomputable section
variable {V : Type} [Fintype V] {l : ℕ}
set_option maxHeartbeats 1200000

def First (r : Rules V) (W : FullWalk V (l+1)) : Prop :=
  W.verts (Fin.last (l+1)) ∈ r.H.verts ∧
  W.verts (Fin.last l).castSucc ∉ r.H.verts ∧
  W.edges (Fin.last l) = s(W.verts (Fin.last (l+1)),W.verts (Fin.last l).castSucc)

def before (W : FullWalk V (l+1)) : FullWalk V l where
  verts a := W.verts a.castSucc
  edges a := W.edges a.castSucc
  hmem a := W.hmem a.castSucc
  hstart a := W.hstart a.castSucc
  hend a := W.hend a.castSucc

theorem retrace (r : Rules V) (W : FullWalk V (l+1)) (fst : First r W)
    (arr : W.verts 0 ∈ r.H.verts)
    (zero : exteriorRank r.F W.support + (r.H.verts ∩ W.support.verts).ncard - 1 = 0)
    (reg : ∀ i j, i ∈ r.H.verts → j ∉ r.H.verts → s(i,j) ∈ r.reg) :
    W.edges (Fin.last l) ∈ repeats r.reg W := by
  obtain ⟨a,b,e⟩ := fst
  have lp : 0 < l := by
    by_contra! z
    have : (Fin.last l).castSucc = 0 := Fin.ext (by simp; omega)
    exact b (this.symm ▸ arr)
  have endEq : W.verts (Fin.last (l+1)) = W.verts 0 := by
    have sub : {W.verts (Fin.last (l+1)),W.verts 0} ⊆ r.H.verts ∩ W.support.verts := by
      exact Set.insert_subset ⟨a,W.mem_support_verts_of_vert (by omega) _⟩
        (Set.singleton_subset_iff.mpr ⟨arr,W.mem_support_verts_of_vert (by omega) _⟩)
    by_contra ne
    have z := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_pair ne] at z
    omega
  have sub : W.support.verts ⊆ (before W).support.verts := by
    rintro v ⟨i,hi⟩
    cases i using Fin.lastCases with
    | cast i => exact ⟨i,hi⟩
    | last =>
      rw [e,Sym2.mem_iff] at hi
      rcases hi with rfl|rfl
      · rw [endEq]
        exact (before W).mem_support_verts_of_vert lp 0
      exact (before W).mem_support_verts_of_vert lp (Fin.last l)
  have seen : W.edges (Fin.last l) ∈ (before W).support.edgeSet := by
    by_contra miss
    have es : insert (W.edges (Fin.last l)) (before W).support.edgeSet ⊆ W.support.edgeSet := by
      rw [ForceWalk.support_edgeSet,ForceWalk.support_edgeSet]
      exact Set.insert_subset (mem_range_self _) (by rintro _ ⟨i,rfl⟩; exact ⟨i.castSucc,rfl⟩)
    have t := Set.ncard_le_ncard es (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem miss] at t
    have f := Set.ncard_le_ncard sub (Set.toFinite _)
    have q := ((before W).support_connected lp).coe.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard] at q
    have pos : 0 < (r.H.verts ∩ W.support.verts).ncard :=
      (Set.ncard_pos (s:=r.H.verts ∩ W.support.verts)).mpr ⟨_,a,W.mem_support_verts_of_vert (by omega) _⟩
    unfold exteriorRank at zero
    omega
  rw [ForceWalk.support_edgeSet] at seen
  obtain ⟨i,hi⟩ := seen
  unfold repeats
  simp only [Finset.mem_filter,Set.Finite.mem_toFinset,ForceWalk.support_edgeSet]
  refine ⟨mem_range_self _,e.symm ▸ reg _ _ a b,?_⟩
  apply Finset.one_lt_card.mpr
  exact ⟨i.castSucc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
    Fin.last l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,Fin.castSucc_ne_last _⟩


lemma split_time (s : ℝ) (u : ℝ) (t : Fin (l+1) → ℝ) :
    Fin.cons u t ∈ orderedSimplex s (l+2) ↔ t ∈ orderedSimplex s (l+1) ∧ u ∈ Icc 0 (t 0) := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨⟨fun i => by simpa using a i.succ, ?_⟩, by simpa using (a 0).1, ?_⟩
    · intro i j h
      simpa using b (Fin.succ_le_succ_iff.mpr h)
    · simpa using b (Fin.zero_le (0 : Fin (l+1)).succ)
  · rintro ⟨⟨a,b⟩,h⟩
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simpa using (show u ∈ Icc (0:ℝ) s from ⟨h.1,h.2.trans (a 0).2⟩)
      | succ i => simpa using a i
    · intro i j hij
      cases j using Fin.cases with
      | zero => rw [le_antisymm hij (Fin.zero_le i)]
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa using h.2.trans (b (Fin.zero_le j))
        | succ i => simpa using b (Fin.succ_le_succ_iff.mp hij)

lemma simplex_cons (s : ℝ) (f : (Fin (l+2) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t in orderedSimplex s (l+2), f t) =
    ∫⁻ t in orderedSimplex s (l+1), ∫⁻ u in Icc (0:ℝ) (t 0), f (Fin.cons u t) := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l+2) => ℝ) 0).symm
  have mp : MeasurePreserving E volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (l+2) => ℝ) 0).symm _
  let g := (orderedSimplex s (l+2)).indicator f
  have mg : Measurable g := hf.indicator (orderedSimplex_measurableSet ..)
  rw [← lintegral_indicator (orderedSimplex_measurableSet ..), ← mp.lintegral_comp mg]
  change (∫⁻ a, g (E a) ∂volume.prod volume) = _
  rw [lintegral_prod_symm' (fun a => g (E a)) (mg.comp E.measurable),
    ← lintegral_indicator (orderedSimplex_measurableSet ..)]
  apply lintegral_congr
  intro t
  have ex (u : ℝ) : E (u,t) = Fin.cons u t := by
    simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  simp only [ex,g,Set.indicator,split_time]
  by_cases a : t ∈ orderedSimplex s (l+1)
  · simp only [a,true_and,↓reduceIte]
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro x
    by_cases h : x ∈ Icc (0:ℝ) (t 0) <;> simp [h]
  simp [a]

lemma gap_cont (n : ℕ) : Continuous (fun t : Fin n → ℝ => orderedGapProd (List.ofFn t)) := by
  induction n with
  | zero => simp [orderedGapProd]; exact continuous_const
  | succ n ih =>
    cases n with
    | zero => simp [orderedGapProd]; exact continuous_const
    | succ n =>
      have eq (t : Fin (n+2) → ℝ) : orderedGapProd (List.ofFn t) =
          |t (Fin.succ 0) - t 0| * orderedGapProd (List.ofFn (fun i => t i.succ : Fin (n+1) → ℝ)) := by
        rw [List.ofFn_succ,List.ofFn_succ]; rfl
      simp_rw [eq]
      exact (by fun_prop : Continuous (fun t : Fin (n+2) → ℝ => |t (Fin.succ 0)-t 0|)).mul
        (ih.comp (show Continuous (fun t : Fin (n+2) → ℝ => fun i : Fin (n+1) => t i.succ) by fun_prop))

def density (k : Kernel V) (W : FullWalk V l) (t : Fin l → ℝ) :=
  (∏ j, k (W.edges j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t))

def charge (k : Kernel V) (s : ℝ) (W : FullWalk V (l+1)) (f : ℝ → ℝ≥0∞) :=
  ∫⁻ t in orderedSimplex s (l+1), density k W t * f (t 0)

omit [Fintype V] in
lemma density_meas (k : Kernel V) (mk : ∀ e, Measurable (k e)) (W : FullWalk V l) :
    Measurable (density k W) := by
  exact (Finset.measurable_prod _ (fun i _ => (mk _).comp (measurable_pi_apply i))).mul
    (ENNReal.measurable_ofReal.comp (gap_cont l).measurable)

omit [Fintype V] in
lemma charge_step (k : Kernel V) (mk : ∀ e, Measurable (k e)) (s : ℝ)
    (W : FullWalk V (l+1)) (j : V) (h : W.verts 0 ≠ j) (b : Bool)
    (f : ℝ → ℝ≥0∞) (mf : Measurable f) :
    charge k s (step W j h b) f = charge k s W (fun t =>
      ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (k s(W.verts 0,j) u * f u)) := by
  unfold charge
  rw [simplex_cons s (fun t => density k (step W j h b) t * f (t 0)) ((density_meas k mk (step W j h b)).mul (mf.comp (measurable_pi_apply 0)))]
  apply setLIntegral_congr_fun (orderedSimplex_measurableSet ..)
  intro t _
  have mm : Measurable (fun u : ℝ => ENNReal.ofReal (t 0-u) * (k s(W.verts 0,j) u * f u)) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul ((mk _).mul mf)
  dsimp only
  rw [← lintegral_const_mul _ mm]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro u hu
  have gap : orderedGapProd (List.ofFn (Fin.cons u t : Fin (l+2) → ℝ)) =
      (t 0-u)*orderedGapProd (List.ofFn t) := by
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [List.ofFn_succ, orderedGapProd, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  unfold density
  simp only [gap, ENNReal.ofReal_mul (sub_nonneg.mpr hu.2), step, Fin.prod_univ_succ,
    Fin.cons_succ,Fin.cons_zero]
  ring

lemma delay_meas (f : ℝ → ℝ≥0∞) (mf : Measurable f) :
    Measurable (fun t : ℝ => ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * f u) := by
  simp_rw [← lintegral_indicator measurableSet_Icc]
  have m : Measurable (fun p : ℝ × ℝ =>
      (Icc (0:ℝ) p.1).indicator (fun u => ENNReal.ofReal (p.1-u) * f u) p.2) := by
    exact ((ENNReal.measurable_ofReal.comp (measurable_fst.sub measurable_snd)).mul
      (mf.comp measurable_snd)).indicator (s:={p : ℝ × ℝ | p.2 ∈ Icc 0 p.1})
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
  exact m.lintegral_prod_right'

lemma stopped_meas (r : Rules V) (ret : Bool) (k : Kernel V) (mk : ∀ e, Measurable (k e))
    (Y : ℝ) (d : ℕ) (W : FullWalk V l) : Measurable (stopped r ret k Y d W) := by
  induction d generalizing l with
  | zero => exact measurable_const
  | succ d ih =>
    rw [funext (fun t => stopped.eq_2 r ret k Y l W t d)]
    by_cases a : stop r ret W
    · simp [a]
    by_cases c : W.verts 0 ∈ r.H.verts
    · simp [a,c]
    simp only [a,c,↓reduceIte]
    apply delay_meas
    apply Finset.measurable_fun_sum
    intro j _
    by_cases h : W.verts 0 = j
    · simp [h]
    simp only [h,↓reduceDIte]
    exact (mk _).mul ((ih _).add (ih _))


abbrev Move (W : FullWalk V l) := {j : V // W.verts 0 ≠ j} × Bool

def child (W : FullWalk V l) (a : Move W) := step W a.1.val a.1.property a.2

lemma moves (W : FullWalk V l) (k : Kernel V) (u : ℝ) (f : FullWalk V (l+1) → ℝ≥0∞) :
    (∑ j : V, if h : W.verts 0 = j then 0 else k s(W.verts 0,j) u *
        (f (step W j h false) + f (step W j h true))) =
    ∑ a : Move W, k s(W.verts 0,a.1.val) u * f (child W a) := by
  rw [Fintype.sum_prod_type]
  let g := fun j : V => if h : W.verts 0 = j then (0:ℝ≥0∞) else k s(W.verts 0,j) u *
        (f (step W j h false) + f (step W j h true))
  rw [← Finset.sum_subset (s₁:= Finset.univ.filter (fun j => W.verts 0 ≠ j))
    (Finset.subset_univ _) (f:=g) (by intro j _ h; simp at h; simp [g,h])]
  rw [Finset.sum_subtype (Finset.univ.filter (fun j => W.verts 0 ≠ j))
    (p:=fun j => W.verts 0 ≠ j) (by simp) g]
  apply Finset.sum_congr rfl
  intro j _
  simp [g,j.property,child,mul_add,add_comm]


def loadAt (r : Rules V) (ret : Bool) (k : Kernel V) (s Y : ℝ) (d : ℕ)
    (W : FullWalk V (l+1)) := charge k s W (stopped r ret k Y d W)

lemma expand (r : Rules V) (ret : Bool) (k : Kernel V) (mk : ∀ e, Measurable (k e))
    (s Y : ℝ) (d : ℕ) (W : FullWalk V (l+1))
    (live : ¬ stop r ret W) (out : W.verts 0 ∉ r.H.verts) :
    loadAt r ret k s Y (d+1) W = ∑ a : Move W, loadAt r ret k s Y d (child W a) := by
  let f := fun (a : Move W) (u : ℝ) =>
    k s(W.verts 0,a.1.val) u * stopped r ret k Y d (child W a) u
  let g := fun (a : Move W) (t : ℝ) =>
    ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * f a u
  have mf (a) : Measurable (f a) := (mk _).mul (stopped_meas _ _ _ mk _ _ _)
  have mg (a) : Measurable (g a) := delay_meas _ (mf a)
  have eq (t : ℝ) : stopped r ret k Y (d+1) W t = ∑ a : Move W, g a t := by
    rw [stopped,ite_eq_right live,ite_eq_right out]
    have m (u : ℝ) := moves W k u (fun Z => stopped r ret k Y d Z u)
    simp_rw [m, Finset.mul_sum]
    exact lintegral_finsetSum _ (f:=fun a u => ENNReal.ofReal (t-u)*f a u)
      (fun a _ => (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul (mf a))
  unfold loadAt charge
  simp_rw [eq, Finset.mul_sum]
  rw [lintegral_finsetSum _ (f:=fun a t => density k W t * g a (t 0))
    (fun a _ => (density_meas k mk W).mul ((mg a).comp (measurable_pi_apply _)))]
  apply Finset.sum_congr rfl
  intro a _
  exact (charge_step k mk s W a.1.val a.1.property a.2 _
    (stopped_meas _ _ _ mk _ _ _)).symm

omit [Fintype V] in
lemma child_inj : Function.Injective (fun p : Σ W : FullWalk V l, Move W => child p.1 p.2) := by
  rintro ⟨W,⟨⟨i,h⟩,a⟩⟩ ⟨Z,⟨⟨j,g⟩,b⟩⟩ q
  change step W i h a = step Z j g b at q
  have ve : W.verts = Z.verts := by
    funext t
    simpa [step] using congrArg (fun U => U.verts t.succ) q
  have ed : W.edges = Z.edges := by
    funext t
    simpa [step] using congrArg (fun U => U.edges t.succ) q
  have wz : W = Z := by cases W; cases Z; cases ve; cases ed; rfl
  subst Z
  have ij : i = j := by
    simpa [step,g] using congrArg (fun U => U.edges 0) q
  subst j
  have ab : a = b := by
    have e := congrArg (fun U => U.verts 0) q
    cases a <;> cases b <;> simp_all [step,Ne.symm h]
  subst b
  rfl

inductive Reached (r : Rules V) (ret : Bool) : {l : ℕ} → FullWalk V (l+1) → Prop
  | initial (i : V) (a : Move (start i))
      (valid : if ret then i ∈ r.H.verts ∧ a.1.val ∉ r.H.verts ∧ a.2 = true
        else i ∉ r.H.verts ∧ ¬ stop r false (start i)) :
      Reached r ret (child (start i) a)
  | grow {l : ℕ} (W : FullWalk V (l+1)) (a : Move W)
      (seen : Reached r ret W) (live : ¬ stop r ret W) (out : W.verts 0 ∉ r.H.verts) :
      Reached r ret (child W a)

def frontier (r : Rules V) (ret : Bool) (l : ℕ) :=
  Finset.univ.filter (fun W : FullWalk V (l+1) => Reached r ret W)

def leaf (r : Rules V) (ret : Bool) (k : Kernel V) (s Y : ℝ) (W : FullWalk V (l+1)) :=
  walkWeight k s W * (if stop r ret W then ENNReal.ofReal Y else if W.verts 0 ∈ r.H.verts then 1 else 0)

lemma layer (r : Rules V) (ret : Bool) (k : Kernel V) (mk : ∀ e, Measurable (k e))
    (s Y : ℝ) (d l : ℕ) :
    ∑ W ∈ frontier r ret l, loadAt r ret k s Y (d+1) W ≤
    (∑ W ∈ frontier r ret l, leaf r ret k s Y W) +
    ∑ W ∈ frontier r ret (l+1), loadAt r ret k s Y d W := by
  let A := (frontier r ret l).filter fun W => ¬ stop r ret W ∧ W.verts 0 ∉ r.H.verts
  let U := A.sigma (fun W => (Finset.univ : Finset (Move W)))
  let f := fun p : Σ W : FullWalk V (l+1), Move W => child p.1 p.2
  have sub : U.image f ⊆ frontier r ret (l+1) := by
    intro Z hz
    obtain ⟨⟨W,a⟩,h,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨m,v,o⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp h).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.grow W a (Finset.mem_filter.mp m).2 v o⟩
  apply le_trans _ (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => bot_le)))
  rw [Finset.sum_image child_inj.injOn, Finset.sum_sigma]
  unfold A
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro W _
  by_cases v : ¬stop r ret W ∧ W.verts 0 ∉ r.H.verts
  · rw [ite_eq_left v,expand r ret k mk s Y d W v.1 v.2]
    exact le_add_self
  apply le_trans _ le_self_add
  unfold loadAt charge leaf
  by_cases h : stop r ret W
  · simp only [stopped,h,↓reduceIte]
    rw [lintegral_mul_const _ (density_meas k mk _)]
    exact le_rfl
  have o := not_not.mp (fun a => v ⟨h,a⟩)
  simp only [stopped,h,o,↓reduceIte,mul_one]
  exact le_rfl


def series (r : Rules V) (ret : Bool) (k : Kernel V) (s Y : ℝ) :=
  ∑' l, ∑ W ∈ frontier r ret l, leaf r ret k s Y W

lemma tail_eq (f : ℕ → ℝ≥0∞) (l : ℕ) :
    (∑' n : ℕ, f (n+l)) = f l + ∑' n : ℕ, f (n+(l+1)) := by
  simpa only [zero_add,Nat.succ_add,Nat.add_succ] using
    tsum_eq_zero_add' (f:=fun n : ℕ => f (n+l)) CompleteLattice.summable

theorem layers (r : Rules V) (ret : Bool) (k : Kernel V) (mk : ∀ e, Measurable (k e))
    (s Y : ℝ) (d l : ℕ) :
    ∑ W ∈ frontier r ret l, loadAt r ret k s Y d W ≤
    ∑' n : ℕ, ∑ W ∈ frontier r ret (n+l), leaf r ret k s Y W := by
  induction d generalizing l with
  | zero => simp [loadAt,charge,stopped]
  | succ d ih =>
    apply (layer r ret k mk s Y d l).trans
    let f := fun i => ∑ W ∈ frontier r ret i, leaf r ret k s Y W
    exact (add_le_add le_rfl (ih (l+1))).trans_eq (tail_eq f l).symm

lemma first_load (r : Rules V) (ret : Bool) (k : Kernel V) (s Y : ℝ) (d : ℕ)
    (W : FullWalk V 1) :
    loadAt r ret k s Y d W = ∫⁻ t in Icc (0:ℝ) s, k (W.edges 0) t * stopped r ret k Y d W t := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have im : e '' orderedSimplex s 1 = Icc 0 s := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht.1 0
    · intro h
      exact ⟨fun _ => x,⟨fun _ => h,monotone_const⟩,rfl⟩
  rw [← im,← (volume_preserving_funUnique (Fin 1) ℝ).setLIntegral_comp_emb e.measurableEmbedding]
  unfold loadAt charge
  apply lintegral_congr
  intro t
  simp [density,orderedGapProd]

theorem position_series (r : Rules V) (k : Kernel V) (mk : ∀ e, Measurable (k e))
    (s Y : ℝ) (su : s ≤ 1) (d : ℕ) (i : V) (out : i ∉ r.H.verts)
    (live : ¬stop r false (start i)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :
    stopped r false k Y d (start i) t ≤ series r false k s Y := by
  cases d with
  | zero => exact bot_le
  | succ d =>
    let W := start i
    let f := fun (a : Move W) (u : ℝ) =>
      k s(W.verts 0,a.1.val) u * stopped r false k Y d (child W a) u
    have mf (a) : Measurable (f a) := (mk _).mul (stopped_meas _ _ _ mk _ _ _)
    have m (u : ℝ) := moves W k u (fun Z => stopped r false k Y d Z u)
    change stopped r false k Y (d+1) W t ≤ _
    rw [stopped,ite_eq_right live,ite_eq_right (show W.verts 0 ∉ r.H.verts from out)]
    simp_rw [m]
    apply le_trans (b:=∫⁻ u in Icc (0:ℝ) s, ∑ a, f a u)
    · apply le_trans _ (lintegral_mono_set (Icc_subset_Icc_right ht.2))
      apply setLIntegral_mono' measurableSet_Icc
      intro u h
      exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr
        (show t-u ≤ 1 by linarith [h.1,ht.2])) _).trans (by rw [one_mul])
    rw [lintegral_finsetSum _ (f:=f) (fun a _ => mf a)]
    have inj : Function.Injective (child W) := fun a b eq =>
      (Sigma.mk.inj (child_inj (a₁:=⟨W,a⟩) (a₂:=⟨W,b⟩) eq)).2 |> eq_of_heq
    have sub : Finset.univ.image (child W) ⊆ frontier r false 0 := by
      intro Z z
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp z
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.initial i a (by simpa using And.intro out live)⟩
    apply le_trans _ (layers r false k mk s Y d 0)
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => bot_le))
    rw [Finset.sum_image inj.injOn]
    apply Finset.sum_le_sum
    intro a _
    rw [first_load]
    simp [child,step,f]


open Filter Topology

lemma mono_stop (r : Rules V) (ret : Bool) (k : Kernel V) (Y : ℝ) (W : FullWalk V l) :
    Monotone (fun d => stopped r ret k Y d W) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing l with
  | zero => intro t; exact bot_le
  | succ d ih =>
    intro t
    rw [stopped.eq_2 r ret k Y l W t d, stopped.eq_2 r ret k Y l W t (d+1)]
    split
    · exact le_rfl
    split
    · exact le_rfl
    apply lintegral_mono
    intro u
    apply mul_le_mul_right
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_rfl
    exact mul_le_mul_right (add_le_add (ih _ u) (ih _ u)) _

lemma front_bound (r : Rules V) (ret : Bool) (k : Kernel V) (mk : ∀ e, Measurable (k e))
    (s Y : ℝ) :
    ∑ W ∈ frontier r ret 0, (⨆ d, loadAt r ret k s Y d W) ≤ series r ret k s Y := by
  apply le_of_tendsto (f:=fun d => ∑ W ∈ frontier r ret 0, loadAt r ret k s Y d W)
    (x:=atTop) _ (Eventually.of_forall fun d => layers r ret k mk s Y d 0)
  apply tendsto_finsetSum
  intro W _
  apply tendsto_atTop_iSup
  intro a b ab
  exact lintegral_mono (fun t => mul_le_mul_right (mono_stop r ret k Y W ab (t 0)) _)


lemma restrict_sum (p : V → Prop) [DecidablePred p] (f : Subtype p → ℝ≥0∞) :
    (∑ i, f i) = ∑ i : V, if h : p i then f ⟨i,h⟩ else 0 := by
  let g := fun i => if h : p i then f ⟨i,h⟩ else 0
  rw [← Finset.sum_subset (s₁:=Finset.univ.filter p) (Finset.subset_univ _)
    (f:=g) (by intro i _ h; simp at h; simp [g,h])]
  rw [Finset.sum_subtype _ (p:=p) (by simp) g]
  apply Finset.sum_congr rfl
  intro i _
  simp [g,i.property]

theorem return_series (r : Rules V) (k : Kernel V) (mk : ∀ e, Measurable (k e))
    (s Y : ℝ) : returnCost r k Y s ≤ series r true k s Y := by
  let U := {i : V // i ∈ r.H.verts}
  let Z := {j : V // j ∉ r.H.verts}
  let w : U × Z → FullWalk V 1 := fun p =>
    step (start p.1.val) p.2.val (show p.1.val ≠ p.2.val from fun e =>
      p.2.property (e ▸ p.1.property)) true
  have inj : Function.Injective w := by
    intro a b eq
    apply Prod.ext
    · apply Subtype.ext
      simpa [w,step,start] using congrArg (fun W => W.verts (Fin.succ 0)) eq
    · apply Subtype.ext
      simpa [w,step,start] using congrArg (fun W => W.verts 0) eq
  have sub : Finset.univ.image w ⊆ frontier r true 0 := by
    intro W h
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,.initial i.val
      (⟨j.val,show i.val ≠ j.val from fun e => j.property (e ▸ i.property)⟩,true) ?_⟩
    exact ⟨i.property,j.property,rfl⟩
  let f := fun (p : U × Z) (t : ℝ) =>
    k (w p |>.edges 0) t * (⨆ d, stopped r true k Y d (w p) t)
  have mf (p : U × Z) : Measurable (f p) :=
    (mk _).mul (Measurable.iSup fun d => stopped_meas _ _ _ mk _ d _)
  have eq : returnCost r k Y s = ∫⁻ t in Icc (0:ℝ) s, ∑ p : U × Z, f p t := by
    apply lintegral_congr
    intro t
    rw [Fintype.sum_prod_type]
    rw [restrict_sum (fun i => i ∈ r.H.verts) (fun i : U => ∑ j : Z, f (i,j) t)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases a : i ∈ r.H.verts
    · simp only [a,↓reduceDIte]
      rw [restrict_sum (fun j => j ∉ r.H.verts) (fun j : Z => f (⟨i,a⟩,j) t)]
      apply Finset.sum_congr rfl
      intro j _
      by_cases b : j ∈ r.H.verts
      · simp [b]
      simp [b,f,w,step,start]
    simp [a]
  rw [eq,lintegral_finsetSum _ (f:=f) (fun p _ => mf p)]
  apply le_trans _ (front_bound r true k mk s Y)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => bot_le))
  rw [Finset.sum_image inj.injOn]
  apply Finset.sum_le_sum
  intro p _
  unfold f
  simp_rw [ENNReal.mul_iSup,first_load]
  exact (lintegral_iSup (f:=fun d t => k (w p |>.edges 0) t * stopped r true k Y d (w p) t)
    (fun d => (mk _).mul (stopped_meas _ _ _ mk _ _ _))
    (fun a b h t => mul_le_mul_right (mono_stop r true k Y (w p) h t) _)).le

lemma return_trace {r : Rules V} {W : FullWalk V (l+1)} (h : Reached r true W) :
    First r W ∧ Disjoint r.H.edgeSet W.support.edgeSet := by
  induction h with
  | initial i a valid =>
    simp only [↓reduceIte] at valid
    obtain ⟨hi,hj,b⟩ := valid
    constructor
    · simpa [First,child,step,start,b] using And.intro hi hj
    · rw [Set.disjoint_left]
      intro e he m
      rw [ForceWalk.support_edgeSet] at m
      obtain ⟨p,rfl⟩ := m
      have p0 : p = 0 := Fin.ext (by omega)
      rw [p0] at he
      have adj : r.H.Adj i a.1.val := by simpa [child,step,start] using he
      exact hj adj.snd_mem
  | @grow l W a seen live out ih =>
    constructor
    · unfold First at *
      have ls (n : ℕ) : Fin.last (n+1) = (Fin.last n).succ := rfl
      simpa only [child,step,ls,← Fin.succ_castSucc,Fin.cons_succ] using ih.1
    · unfold child
      rw [step_edges,Set.disjoint_left]
      intro e he m
      rcases m with rfl|m
      · exact out (show r.H.Adj (W.verts 0) a.1.val from he).fst_mem
      exact Set.disjoint_left.mp ih.2 he m

theorem zero_gain {r : Rules V} {W : FullWalk V (l+1)} (h : Reached r true W)
    (arr : W.verts 0 ∈ r.H.verts)
    (zero : exteriorRank r.F W.support + (r.H.verts ∩ W.support.verts).ncard - 1 = 0)
    (reg : ∀ i j, i ∈ r.H.verts → j ∉ r.H.verts → s(i,j) ∈ r.reg) :
    1 ≤ (repeats r.reg W).card :=
  Finset.card_pos.mpr ⟨_,retrace r W (return_trace h).1 arr zero reg⟩

def jump (r : Rules V) (ret : Bool) (D : (⊤ : SimpleGraph V).Subgraph) :=
  if ret then exteriorRank r.F D + (r.H.verts ∩ D.verts).ncard - 1 else exteriorRank r.F D

def base (r : Rules V) (ret : Bool) := if ret then exteriorRank r.F r.H else 0

lemma rank_jump {r : Rules V} {ret : Bool} {W : FullWalk V (l+1)} (h : Reached r ret W)
    (hc : r.H.Connected) :
    exteriorRank r.F ((if ret then r.H else ⊥) ⊔ W.support) =
      base r ret + jump r ret W.support := by
  cases ret
  · simp [base,jump]
  · have a := return_trace h
    exact exterior_rank_union r.F _ _ hc (W.support_connected (by omega)) a.2
      ⟨_,a.1.1,W.mem_support_verts_of_vert (by omega) _⟩

structure Ready (r : Rules V) (R : ℕ) : Prop where
  connected : r.H.Connected
  initial : ∀ ret i, ¬stop r ret (start i)
  hk : 10 ≤ r.K
  hd : 0 < r.δ
  hu : r.δ < 1/10
  g : r.g = firstRank (K:=r.K) (by have := hk; omega) r.δ (-30)
  rank : R = firstRank (K:=r.K) (by have := hk; omega) r.δ (-64)
  regular : ∀ i j, i ∈ r.H.verts → j ∉ r.H.verts → s(i,j) ∈ r.reg

lemma reached_bounds {r : Rules V} {R : ℕ} (q : Ready r R) {ret : Bool}
    {W : FullWalk V (l+1)} (h : Reached r ret W) :
    W.support.edgeSet.ncard ≤ r.n ∧ (repeats r.reg W).card ≤ r.M ∧
    base r ret + jump r ret W.support ≤ R := by
  rw [← rank_jump h q.connected, q.rank]
  cases h with
  | initial i a _ => exact stop_bounds r ret _ (q.initial ret i) a.1.val a.1.property a.2 q.hk q.hd q.hu q.g
  | grow W a _ live _ => exact stop_bounds r ret _ live a.1.val a.1.property a.2 q.hk q.hd q.hu q.g

end
end CoulombR3.Section3.Exterior


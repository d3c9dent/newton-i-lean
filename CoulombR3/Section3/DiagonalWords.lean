import CoulombR3.Section3.DiagonalStopped
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior
variable {l : ℕ}

abbrev Seq (V : Type) (l : ℕ) := Fin l → Sym2 V

def cons (e : Sym2 V) (W : Seq V l) : Seq V (l+1) := Fin.cons e W

def used (W : Seq V l) : Finset (Sym2 V) := Finset.univ.image W

omit [Fintype V] in
lemma used_cons (e : Sym2 V) (W : Seq V l) : used (cons e W) = insert e (used W) := by
  ext x
  simp [used,cons,Fin.exists_fin_succ,eq_comm]

def density (k : Kernel V) (W : Seq V l) (t : Fin l → ℝ) :=
  (∏ j, k (W j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t))

def loadWord (k : Kernel V) (s : ℝ) (W : Seq V (l+1)) (f : ℝ → ℝ≥0∞) :=
  ∫⁻ t in orderedSimplex s (l+1), density k W t * f (t 0)

omit [Fintype V] in
lemma density_meas (k : Kernel V) (mk : ∀ e, Measurable (k e)) (W : Seq V l) :
    Measurable (density k W) := by
  exact (Finset.measurable_prod _ (fun i _ => (mk _).comp (measurable_pi_apply i))).mul
    (ENNReal.measurable_ofReal.comp (gap_cont l).measurable)

omit [Fintype V] in
lemma loadWord_step (k : Kernel V) (mk : ∀ e, Measurable (k e)) (s : ℝ)
    (W : Seq V (l+1)) (e : Sym2 V)
    (f : ℝ → ℝ≥0∞) (mf : Measurable f) :
    loadWord k s (cons e W) f = loadWord k s W (fun t =>
      ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (k e u * f u)) := by
  unfold loadWord
  rw [simplex_cons s (fun t => density k (cons e W) t * f (t 0)) ((density_meas k mk (cons e W)).mul (mf.comp (measurable_pi_apply 0)))]
  apply setLIntegral_congr_fun (orderedSimplex_measurableSet ..)
  intro t _
  have mm : Measurable (fun u : ℝ => ENNReal.ofReal (t 0-u) * (k e u * f u)) :=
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
  simp only [gap, ENNReal.ofReal_mul (sub_nonneg.mpr hu.2), cons, Fin.prod_univ_succ,
    Fin.cons_succ,Fin.cons_zero]
  ring


omit [Fintype V] in
lemma bills_meas (J : Finset (Sym2 V)) (stop : Finset (Sym2 V) → Prop) (k : Kernel V)
    (mk : ∀ e, Measurable (k e)) (B Y : ℝ≥0∞) (d : ℕ) (D : Finset (Sym2 V)) :
    Measurable (bills J stop k B Y d D) := by
  induction d generalizing D with
  | zero => exact measurable_const
  | succ d ih =>
    rw [funext (fun t => bills.eq_2 J stop k B Y D t d)]
    by_cases a : stop D
    · simp [a]
    simp only [a,↓reduceIte]
    apply Measurable.add measurable_const
    apply delay_meas
    exact Finset.measurable_fun_sum J (fun e _ => (mk e).mul (ih _))

def loadAtWord (J : Finset (Sym2 V)) (stop : Finset (Sym2 V) → Prop)
    (k : Kernel V) (B Y : ℝ≥0∞) (s : ℝ) (d : ℕ) (W : Seq V (l+1)) :=
  loadWord k s W (bills J stop k B Y d (used W))

def price (stop : Finset (Sym2 V) → Prop) (B Y : ℝ≥0∞) (D : Finset (Sym2 V)) :=
  if stop D then Y else B

def terminal (stop : Finset (Sym2 V) → Prop) (k : Kernel V) (B Y : ℝ≥0∞)
    (s : ℝ) (W : Seq V l) := edgeWordWeight k s W * price stop B Y (used W)

omit [Fintype V] in
lemma load_succ (J : Finset (Sym2 V)) (stop : Finset (Sym2 V) → Prop)
    (k : Kernel V) (mk : ∀ e, Measurable (k e)) (B Y : ℝ≥0∞)
    (s : ℝ) (d : ℕ) (W : Seq V (l+1)) :
    loadAtWord J stop k B Y s (d+1) W =
      terminal stop k B Y s W + if stop (used W) then 0 else
        ∑ e ∈ J, loadAtWord J stop k B Y s d (cons e W) := by
  have base (C : ℝ≥0∞) : loadWord k s W (fun _ => C) = edgeWordWeight k s W * C := by
    unfold loadWord
    rw [lintegral_mul_const _ (density_meas k mk _)]
    rfl
  by_cases h : stop (used W)
  · unfold loadAtWord terminal price
    rw [ite_eq_left h,ite_eq_left h,add_zero]
    simpa only [loadWord,bills,h,↓reduceIte] using base Y
  let f := fun (e : Sym2 V) (u : ℝ) => k e u * bills J stop k B Y d (insert e (used W)) u
  let g := fun (e : Sym2 V) (t : ℝ) =>
    ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * f e u
  have mf (e) : Measurable (f e) := (mk _).mul (bills_meas _ _ _ mk _ _ _ _)
  have mg (e) : Measurable (g e) := delay_meas _ (mf e)
  have eq (t : ℝ) : bills J stop k B Y (d+1) (used W) t = B + ∑ e ∈ J, g e t := by
    rw [bills,ite_eq_right h]
    simp_rw [Finset.mul_sum]
    exact congrArg (B + ·) (lintegral_finsetSum J (f:=fun e u => ENNReal.ofReal (t-u)*f e u)
      (fun e _ => (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul (mf e)))
  unfold loadAtWord terminal price
  rw [ite_eq_right h,ite_eq_right h,← base B]
  unfold loadWord
  simp_rw [eq,mul_add,Finset.mul_sum]
  rw [lintegral_add_left (f:=fun t => density k W t * B) ((density_meas k mk W).mul measurable_const),
    lintegral_finsetSum J (f:=fun e t => density k W t * g e (t 0))
      (fun e _ => (density_meas k mk W).mul ((mg e).comp (measurable_pi_apply _)))]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [used_cons]
  exact (loadWord_step k mk s W e _ (bills_meas _ _ _ mk _ _ _ _)).symm

def row (good : Finset (Sym2 V) → Prop) (l : ℕ) :=
  Finset.univ.filter fun W : Seq V (l+1) => good (used W)

omit [Fintype V] in
lemma cons_inj : Function.Injective (fun p : Seq V l × Sym2 V => cons p.2 p.1) := by
  intro a b eq
  apply Prod.ext
  · funext i
    simpa [cons] using congrFun eq i.succ
  simpa [cons] using congrFun eq 0

lemma word_layer (J : Finset (Sym2 V)) (stop good : Finset (Sym2 V) → Prop)
    (k : Kernel V) (mk : ∀ e, Measurable (k e)) (B Y : ℝ≥0∞)
    (s : ℝ) (d l : ℕ)
    (grow : ∀ D, good D → ¬stop D → ∀ e ∈ J, good (insert e D)) :
    ∑ W ∈ row good l, loadAtWord J stop k B Y s (d+1) W ≤
    (∑ W ∈ row good l, terminal stop k B Y s W) +
      ∑ W ∈ row good (l+1), loadAtWord J stop k B Y s d W := by
  let L := (row good l).filter fun W => ¬stop (used W)
  let f := fun p : Seq V (l+1) × Sym2 V => cons p.2 p.1
  have sub : (L ×ˢ J).image f ⊆ row good (l+1) := by
    intro Z hz
    obtain ⟨⟨W,e⟩,h,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨m,v⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h).1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    unfold f
    rw [used_cons]
    exact grow _ (Finset.mem_filter.mp m).2 v e (Finset.mem_product.mp h).2
  apply le_trans _ (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => bot_le)))
  rw [Finset.sum_image cons_inj.injOn, Finset.sum_product]
  unfold L
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro W _
  rw [load_succ J stop k mk]
  by_cases v : stop (used W) <;> simp [v]

def totalWords (good stop : Finset (Sym2 V) → Prop) (k : Kernel V) (B Y : ℝ≥0∞) (s : ℝ) :=
  ∑' l : ℕ, ∑ W ∈ row good l, terminal stop k B Y s W

theorem word_layers (J : Finset (Sym2 V)) (stop good : Finset (Sym2 V) → Prop)
    (k : Kernel V) (mk : ∀ e, Measurable (k e)) (B Y : ℝ≥0∞) (s : ℝ)
    (grow : ∀ D, good D → ¬stop D → ∀ e ∈ J, good (insert e D)) (d l : ℕ) :
    ∑ W ∈ row good l, loadAtWord J stop k B Y s d W ≤
    ∑' n : ℕ, ∑ W ∈ row good (n+l), terminal stop k B Y s W := by
  induction d generalizing l with
  | zero => simp [loadAtWord,loadWord,bills]
  | succ d ih =>
    apply (word_layer J stop good k mk B Y s d l grow).trans
    let f := fun i => ∑ W ∈ row good i, terminal stop k B Y s W
    exact (add_le_add le_rfl (ih (l+1))).trans_eq (tail_eq f l).symm

omit [Fintype V] in
lemma load_first (J : Finset (Sym2 V)) (stop : Finset (Sym2 V) → Prop)
    (k : Kernel V) (B Y : ℝ≥0∞) (s : ℝ) (d : ℕ) (e : Sym2 V) :
    loadAtWord J stop k B Y s d (fun _ : Fin 1 => e) =
      ∫⁻ t in Icc (0:ℝ) s, k e t * bills J stop k B Y d {e} t := by
  let a := MeasurableEquiv.funUnique (Fin 1) ℝ
  have im : a '' orderedSimplex s 1 = Icc 0 s := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht.1 0
    · intro h
      exact ⟨fun _ => x,⟨fun _ => h,monotone_const⟩,rfl⟩
  rw [← im,← (volume_preserving_funUnique (Fin 1) ℝ).setLIntegral_comp_emb a.measurableEmbedding]
  unfold loadAtWord loadWord
  apply lintegral_congr
  intro t
  simp [density,orderedGapProd,used]

theorem first_bills (J : Finset (Sym2 V)) (stop good : Finset (Sym2 V) → Prop)
    (k : Kernel V) (mk : ∀ e, Measurable (k e)) (B Y : ℝ≥0∞) (s : ℝ)
    (start : ∀ e ∈ J, good {e})
    (grow : ∀ D, good D → ¬stop D → ∀ e ∈ J, good (insert e D)) (d : ℕ) :
    (∫⁻ t in Icc (0:ℝ) s, ∑ e ∈ J, k e t * bills J stop k B Y d {e} t) ≤
      totalWords good stop k B Y s := by
  let f := fun (e : Sym2 V) (_ : Fin 1) => e
  have inj : Function.Injective f := fun _ _ h => congrFun h 0
  have sub : J.image f ⊆ row good 0 := by
    intro W hw
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [used,f] using start e he⟩
  apply le_trans _ (word_layers J stop good k mk B Y s grow d 0)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => bot_le))
  rw [Finset.sum_image inj.injOn,
    lintegral_finsetSum J (f:=fun e t => k e t * bills J stop k B Y d {e} t)
      (fun e _ => (mk e).mul (bills_meas _ _ _ mk _ _ _ _))]
  exact Finset.sum_le_sum fun e _ => (load_first J stop k B Y s d e).symm.le

end
end CoulombR3.Section3.Diagonal

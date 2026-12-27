import CoulombR3.Section3.ExternalPaper
open SimpleGraph Set MeasureTheory Filter
open scoped Classical ENNReal Topology
namespace CoulombR3.Section3.Exterior
open Section1 Section2 Section2.Sync Section2.Repeat
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

def source (k : Kernel V) (X : Signal V) (i : V) (u : ℝ) :=
  ∑ j : V, if i = j then 0 else k s(i,j) u * (X i u + X j u)

def flow (k : Kernel V) (X : Signal V) (i : V) (t : ℝ) :=
  ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * source k X i u

def iter (r : Rules V) (k : Kernel V) (data : Signal V) : ℕ → Signal V
  | 0 => fun _ _ => 0
  | d+1 => fun i => if i ∈ r.H.verts then data i else flow k (iter r k data d) i

def response (r : Rules V) (k : Kernel V) (data : Signal V) : Signal V :=
  fun i t => ⨆ d, iter r k data d i t

variable {r : Rules V} {k : Kernel V} {data X Z : Signal V} {s Y L : ℝ}

lemma source_mono (k : Kernel V) (h : X ≤ Z) (i : V) (u : ℝ) : source k X i u ≤ source k Z i u := by
  apply Finset.sum_le_sum
  intro j _
  split
  · exact le_rfl
  exact mul_le_mul_right (add_le_add (h i u) (h j u)) _

lemma source_meas (mk : ∀ e, Measurable (k e)) (mx : ∀ i, Measurable (X i)) (i : V) :
    Measurable (source k X i) := by
  unfold source
  apply Finset.measurable_fun_sum
  intro j _
  by_cases h : i = j
  · simp [h]
  simp only [h,↓reduceIte]
  exact (mk _).mul ((mx i).add (mx j))

lemma iter_mono (r : Rules V) (k : Kernel V) (data : Signal V) : Monotone (iter r k data) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d with
  | zero => exact bot_le
  | succ d ih =>
    intro i t
    simp only [iter]
    split
    · exact le_rfl
    exact lintegral_mono (fun u => mul_le_mul_right (source_mono k ih i u) _)

lemma iter_meas (r : Rules V) (mk : ∀ e, Measurable (k e))
    (md : ∀ i ∈ r.H.verts, Measurable (data i)) (d : ℕ) (i : V) :
    Measurable (iter r k data d i) := by
  induction d generalizing i with
  | zero => exact measurable_const
  | succ d ih =>
    simp only [iter]
    split
    · exact md _ (by assumption)
    exact delay_meas _ (source_meas mk ih _)

lemma flow_difference (hs : s ≤ 1) (hy : 0 ≤ Y) (hl : 0 ≤ L)
    (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L) (d : ℕ)
    (h : ∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ Z i t + tail (Fintype.card V * L * 2) Y d t)
    (i : V) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :
    flow k X i t ≤ flow k Z i t + tail (Fintype.card V * L * 2) Y (d+1) t := by
  let A := (Fintype.card V : ℝ) * L * 2
  have ha : 0 ≤ A := by unfold A; positivity
  unfold flow source
  rw [← tail_step ha hy ht.1, ← lintegral_add_right _ (by unfold tail; fun_prop)]
  apply setLIntegral_mono' measurableSet_Icc
  intro u hu
  have us : u ∈ Icc (0:ℝ) s := ⟨hu.1,hu.2.trans ht.2⟩
  let q := tail A Y d u
  have cost : ENNReal.ofReal A * q =
      ∑ _i : V, ENNReal.ofReal L * (q + q) := by
    unfold A
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    norm_num
    ring
  have gap : ENNReal.ofReal (t-u) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [hu.1,ht.2])
  rw [cost, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases e : i = j
  · simp [e]
  simp only [e, ↓reduceIte]
  have a := h i u us
  have b := h j u us
  apply le_trans (mul_le_mul_right (mul_le_mul_right (add_le_add a b) _) _)
  rw [add_add_add_comm, mul_add, mul_add]
  apply add_le_add le_rfl
  exact (mul_le_mul_left gap _).trans (by rw [one_mul]; exact mul_le_mul_left (kx _ u us) _)

lemma iter_difference (hs : s ≤ 1) (hl : 0 ≤ L)
    (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L)
    (inside : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, data i t ≤ 1)
    (d : ℕ) (i : V) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :
    iter r k data (d+1) i t ≤ iter r k data d i t + tail (Fintype.card V * L * 2) 1 d t := by
  induction d generalizing i t with
  | zero =>
    by_cases a : i ∈ r.H.verts
    · simpa [iter,a,tail] using inside i a t ht
    simp [iter,a,flow,source,tail]
  | succ d ih =>
    simp only [iter]
    split
    · exact le_self_add
    exact flow_difference hs zero_le_one hl kx d ih i t ht

lemma response_finite (hs : s ≤ 1) (hl : 0 ≤ L)
    (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L)
    (inside : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, data i t ≤ 1)
    (i : V) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) : response r k data i t ≠ ⊤ := by
  let A := (Fintype.card V : ℝ) * L * 2
  have a (d : ℕ) : iter r k data d i t ≤ ∑ j ∈ Finset.range d, tail A 1 j t := by
    induction d with
    | zero => simp [iter]
    | succ d ih =>
      rw [Finset.sum_range_succ]
      exact (iter_difference hs hl kx inside d i t ht).trans (add_le_add ih le_rfl)
  have b : response r k data i t ≤ ∑' j, tail A 1 j t :=
    iSup_le fun d => (a d).trans (sum_le_tsum _)
  apply ne_of_lt (b.trans_lt _)
  simp only [tail,one_mul]
  have ap : 0 ≤ A*t := by unfold A; positivity [ht.1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    (Real.summable_pow_div_factorial (A*t))]
  exact ENNReal.ofReal_lt_top


lemma response_data (k : Kernel V) (data : Signal V) {i : V} (hi : i ∈ r.H.verts) (t : ℝ) :
    response r k data i t = data i t := by
  apply le_antisymm
  · apply iSup_le
    rintro (_|d)
    · exact bot_le
    simp [iter,hi]
  exact le_iSup_of_le 1 (by simp [iter,hi])

lemma response_eq (mk : ∀ e, Measurable (k e)) (md : ∀ i ∈ r.H.verts, Measurable (data i))
    (_hl : 0 ≤ L) (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L) :
    equation r k s (response r k data) := by
  intro i hi t ht
  let g := fun d u => ENNReal.ofReal (t-u) * source k (iter r k data d) i u
  have mono : Monotone g := fun a b h u =>
    mul_le_mul_right (source_mono k (iter_mono r k data h) i u) _
  have meas (d) : Measurable (g d) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul
      (source_meas mk (iter_meas r mk md d) i)
  have eq (d : ℕ) : (∫⁻ u in Icc (0:ℝ) t, g d u) = iter r k data (d+1) i t := by
    simp only [iter,hi,↓reduceIte]
    rfl
  have lim (u : ℝ) (a : u ∈ Icc (0:ℝ) t) :
      (⨆ d, g d u) = ENNReal.ofReal (t-u) * source k (response r k data) i u := by
    apply tendsto_nhds_unique (tendsto_atTop_iSup (f:=fun d => g d u) (fun _ _ h => mono h u))
    apply ENNReal.Tendsto.const_mul _ (.inr ENNReal.ofReal_ne_top)
    unfold source
    apply tendsto_finsetSum
    intro j _
    by_cases h : i = j
    · simp [h]
    simp only [h,↓reduceIte]
    have conv (x : V) : Tendsto (fun d => iter r k data d x u) atTop (𝓝 (response r k data x u)) :=
      tendsto_atTop_iSup (fun _ _ h => iter_mono r k data h x u)
    exact ENNReal.Tendsto.const_mul ((conv i).add (conv j))
      (.inr (ne_of_lt ((kx _ u ⟨a.1,a.2.trans ht.2⟩).trans_lt ENNReal.ofReal_lt_top)))
  have val : response r k data i t = ∫⁻ u in Icc (0:ℝ) t, ⨆ d, g d u := by
    rw [lintegral_iSup meas mono]
    simp_rw [eq]
    apply le_antisymm
    · apply iSup_le
      intro d
      exact le_iSup_of_le d (iter_mono r k data (Nat.le_succ d) i t)
    exact iSup_le fun d => le_iSup (fun n => iter r k data n i t) (d+1)
  rw [val]
  exact setLIntegral_congr_fun measurableSet_Icc lim

theorem compare {k' : Kernel V} (hs : s ≤ 1) (hy : 0 ≤ Y) (hl : 0 ≤ L)
    (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L)
    (dom : ∀ e u, u ∈ Icc (0:ℝ) s → k' e u ≤ k e u)
    (bd : ∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal Y)
    (inside : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ Z i t)
    (sub : ∀ i, i ∉ r.H.verts → ∀ t ∈ Icc (0:ℝ) s, X i t ≤ flow k' X i t)
    (sol : equation r k s Z) (i : V) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) : X i t ≤ Z i t := by
  let A := (Fintype.card V : ℝ)*L*2
  have step (d : ℕ) (x : V) (u : ℝ) (hu : u ∈ Icc (0:ℝ) s) :
      X x u ≤ Z x u + tail A Y d u := by
    induction d generalizing x u with
    | zero => exact (bd x u hu).trans (by simp [tail])
    | succ d ih =>
      by_cases a : x ∈ r.H.verts
      · exact (inside x a u hu).trans le_self_add
      rw [sol x a u hu]
      apply (sub x a u hu).trans
      apply le_trans _ (flow_difference hs hy hl kx d ih x u hu)
      apply setLIntegral_mono' measurableSet_Icc
      intro v hv
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro j _
      split
      · exact le_rfl
      exact mul_le_mul_left (dom _ v ⟨hv.1,hv.2.trans hu.2⟩) _
  have lim : Tendsto (fun d => tail A Y d t) atTop (𝓝 0) := by
    simpa [tail] using ENNReal.tendsto_ofReal
      ((FloorSemiring.tendsto_pow_div_factorial_atTop (A*t)).const_mul Y)
  have a := ge_of_tendsto (lim.const_add (Z i t)) (Eventually.of_forall fun d => step d i t ht)
  simpa using a

theorem unique_on (hs : s ≤ 1) (hp : 0 ≤ s) (hl : 0 ≤ L)
    (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L)
    (eq : equation r k s X) (eq' : equation r k s Z)
    (xf : ∀ i, X i s ≠ ⊤) (zf : ∀ i, Z i s ≠ ⊤)
    (a : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t = Z i t)
    (b : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, Z i t ≤ 1) :
    ∀ i t, t ∈ Icc (0:ℝ) s → X i t = Z i t := by
  obtain ⟨Y,hY,y⟩ := signal_bound eq hp xf (fun i hi t ht => (a i hi t ht).trans_le (b i hi t ht))
  obtain ⟨U,hU,u⟩ := signal_bound eq' hp zf b
  intro i t ht
  exact le_antisymm
    (compare hs hY hl kx (fun _ _ _ => le_rfl) y (fun j hj v hv => (a j hj v hv).le)
      (fun j hj v hv => (eq j hj v hv).le) eq' i t ht)
    (compare hs hU hl kx (fun _ _ _ => le_rfl) u (fun j hj v hv => (a j hj v hv).ge)
      (fun j hj v hv => (eq' j hj v hv).le) eq i t ht)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev MatrixField (V E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  V → V → ℝ → Bool → E →L[ℝ] E

def dominated (k : Kernel V) (s : ℝ) (A : MatrixField V E) :=
  ∀ i j, i ≠ j → ∀ t ∈ Icc (0:ℝ) s, ∀ b, ‖A i j t b‖ₑ ≤ k s(i,j) t

def absIter (r : Rules V) (A : MatrixField V E) (data : Signal V) : ℕ → Signal V
  | 0 => fun _ _ => 0
  | d+1 => fun i t => if i ∈ r.H.verts then data i t else
      ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * ∑ j : V, if i = j then 0 else
        ‖A i j u false‖ₑ * absIter r A data d i u + ‖A i j u true‖ₑ * absIter r A data d j u

def absResponse (r : Rules V) (A : MatrixField V E) (data : Signal V) : Signal V :=
  fun i t => ⨆ d, absIter r A data d i t

def absReturn (r : Rules V) (A : MatrixField V E) (X : Signal V) (s : ℝ) :=
  ∫⁻ t in Icc (0:ℝ) s, ∑ i : V, if i ∈ r.H.verts then
    ∑ j : V, if j ∈ r.H.verts then 0 else ‖A i j t true‖ₑ * X j t else 0

theorem abs_response_le {A : MatrixField V E} (dom : dominated k s A)
    (r : Rules V) (data : Signal V) (i : V) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :
    absResponse r A data i t ≤ response r k data i t := by
  apply iSup_mono
  intro d
  induction d generalizing i t with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [absIter,iter]
    split
    · exact le_rfl
    apply setLIntegral_mono' measurableSet_Icc
    intro u hu
    have us : u ∈ Icc (0:ℝ) s := ⟨hu.1,hu.2.trans ht.2⟩
    apply mul_le_mul_right
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_rfl
    next ne =>
      rw [mul_add]
      exact add_le_add (mul_le_mul' (dom i j ne u us false) (ih i u us))
        (mul_le_mul' (dom i j ne u us true) (ih j u us))

lemma abs_return_le {A : MatrixField V E} (dom : dominated k s A) (r : Rules V)
    (h : ∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ Z i t) :
    absReturn r A X s ≤ returned r k Z s := by
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  apply Finset.sum_le_sum
  intro i _
  split
  next a =>
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_rfl
    next b =>
      exact mul_le_mul' (dom i j (fun e => b (e ▸ a)) t ht true) (h j t ht)
  exact le_rfl

def matrixEquation (r : Rules V) (A : MatrixField V E) (s : ℝ) (X : V → ℝ → E) : Prop :=
  ∀ i, i ∉ r.H.verts → ∀ t ∈ Icc (0:ℝ) s,
    X i t = ∫ u in Icc (0:ℝ) t, (t-u) • ∑ j : V, if i = j then 0 else
      A i j u false (X i u) + A i j u true (X j u)

lemma matrix_sub {A : MatrixField V E} {U : V → ℝ → E} (dom : dominated k s A)
    (eq : matrixEquation r A s U) (i : V) (hi : i ∉ r.H.verts) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :
    ‖U i t‖ₑ ≤ flow k (fun j v => ‖U j v‖ₑ) i t := by
  rw [eq i hi t ht]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply setLIntegral_mono' measurableSet_Icc
  intro u hu
  have us : u ∈ Icc (0:ℝ) s := ⟨hu.1,hu.2.trans ht.2⟩
  rw [← ofReal_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2),
    ENNReal.ofReal_mul (sub_nonneg.mpr hu.2),ofReal_norm]
  apply mul_le_mul_right
  apply (eNorm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j _
  by_cases ne : i = j
  · simp [ne]
  simp only [ne,↓reduceIte,mul_add]
  have le (b : Bool) (x : E) : ‖A i j u b x‖ₑ ≤ k s(i,j) u * ‖x‖ₑ := by
    apply le_trans _ (mul_le_mul_left (dom i j ne u us b) _)
    simpa [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm] using
      ENNReal.ofReal_le_ofReal ((A i j u b).le_opNorm x)
  exact (eNorm_add_le ..).trans (add_le_add (le _ _) (le _ _))

theorem matrix_comparison {A : MatrixField V E} {U : V → ℝ → E} (dom : dominated k s A)
    (eq : matrixEquation r A s U) (cont : ∀ i, i ∉ r.H.verts → ContinuousOn (U i) (Icc 0 s))
    (inside : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, ‖U i t‖ₑ ≤ 1)
    (hs : s ≤ 1) (hl : 0 ≤ L) (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L)
    (sol : equation r k s (response r k (fun _ _ => 1))) :
    ∀ i t, t ∈ Icc (0:ℝ) s → ‖U i t‖ₑ ≤ response r k (fun _ _ => 1) i t := by
  have a (i : V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) s, ‖U i t‖ₑ ≤ ENNReal.ofReal C := by
    by_cases h : i ∈ r.H.verts
    · exact ⟨1,zero_le_one,fun t ht => by simpa using inside i h t ht⟩
    obtain ⟨C,b⟩ := isCompact_Icc.bddAbove_image (cont i h).norm
    refine ⟨max 0 C,le_max_left ..,fun t ht => ?_⟩
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((b (mem_image_of_mem _ ht)).trans (le_max_right ..))
  choose C cp cost using a
  exact compare (X:=fun i t => ‖U i t‖ₑ) (Y:=∑ i, C i) hs
    (Finset.sum_nonneg (fun i _ => cp i)) hl kx (fun _ _ _ => le_rfl)
    (fun i t ht => (cost i t ht).trans (ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (f:=C) (fun j _ => cp j) (Finset.mem_univ i))))
    (fun i h t ht => (inside i h t ht).trans_eq (response_data k (fun _ _ => 1) h t).symm)
    (matrix_sub dom eq) sol

/-- Prescribed data are only used on H. Uniqueness is restricted to the common interval.
The norm series includes both choices of endpoint at every step. -/
def Outside (r : Rules V) (k : Kernel V) (s N α σ : ℝ) : Prop :=
  (∀ data : Signal V, (∀ i ∈ r.H.verts, Measurable (data i)) →
    (∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, data i t ≤ 1) →
    let X := response r k data
    (∀ i, Measurable (X i)) ∧
    (∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t = data i t) ∧
    equation r k s X ∧
    (∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal (N^2)) ∧
    returned r k X s ≤ ENNReal.ofReal (N^(-min α σ/2)) ∧
    (∀ Z : Signal V, equation r k s Z → (∀ i, Z i s ≠ ⊤) →
      (∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, Z i t = data i t) →
      ∀ i t, t ∈ Icc (0:ℝ) s → Z i t = X i t)) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : MatrixField V E),
    dominated k s A →
    (∀ data : Signal V, (∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, data i t ≤ 1) →
      (∀ i t, t ∈ Icc (0:ℝ) s → absResponse r A data i t ≤ ENNReal.ofReal (N^2)) ∧
      absReturn r A (absResponse r A data) s ≤ ENNReal.ofReal (N^(-min α σ/2))) ∧
    (∀ U : V → ℝ → E, matrixEquation r A s U →
      (∀ i, i ∉ r.H.verts → ContinuousOn (U i) (Icc 0 s)) →
      (∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, ‖U i t‖ₑ ≤ 1) →
      (∀ i t, t ∈ Icc (0:ℝ) s → ‖U i t‖ₑ ≤ ENNReal.ofReal (N^2)) ∧
      absReturn r A (fun i t => ‖U i t‖ₑ) s ≤ ENNReal.ofReal (N^(-min α σ/2))))

lemma solve_outside {N α σ : ℝ} (hs : s ≤ 1) (hp : 0 ≤ s) (hl : 0 ≤ L)
    (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L)
    (mk : ∀ e, Measurable (k e))
    (bound : ∀ X : Signal V, equation r k s X → (∀ i, X i s ≠ ⊤) →
      (∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ 1) →
      (∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal (N^2)) ∧
      returned r k X s ≤ ENNReal.ofReal (N^(-min α σ/2))) :
    Outside r k s N α σ := by
  constructor
  · intro data md b X
    have eq := response_eq mk md hl kx
    have finite := fun i => response_finite hs hl kx b i s ⟨hp,le_rfl⟩
    have xb : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ 1 :=
      fun i a t ht => (response_data k data a t).trans_le (b i a t ht)
    obtain ⟨pos,ret⟩ := bound X eq finite xb
    refine ⟨fun i => Measurable.iSup fun d => iter_meas r mk md d i,
      fun i a t _ => response_data _ _ a t,eq,pos,ret,?_⟩
    intro Z z zf h
    exact unique_on hs hp hl kx z eq zf finite
      (fun i a t ht => (h i a t ht).trans (response_data k data a t).symm) xb
  intro E _ _ A dom
  let one : Signal V := fun _ _ => 1
  have om : ∀ i ∈ r.H.verts, Measurable (one i) := fun _ _ => measurable_const
  have ob : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, one i t ≤ 1 := fun _ _ _ _ => le_rfl
  have eq := response_eq mk om hl kx
  obtain ⟨pos,ret⟩ := bound (response r k one) eq
    (fun i => response_finite hs hl kx ob i s ⟨hp,le_rfl⟩)
    (fun i a t _ => (response_data k one a t).le)
  have finish (X : Signal V) (le : ∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ response r k one i t) :
      (∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal (N^2)) ∧
      absReturn r A X s ≤ ENNReal.ofReal (N^(-min α σ/2)) :=
    ⟨fun i t ht => (le i t ht).trans (pos i t ht),(abs_return_le dom r le).trans ret⟩
  constructor
  · intro data b
    apply finish
    intro i t ht
    apply (abs_response_le dom r data i t ht).trans
    apply iSup_mono
    intro d
    induction d generalizing i t with
    | zero => exact le_rfl
    | succ d ih =>
      simp only [iter]
      split
      · exact b _ (by assumption) _ ht
      apply setLIntegral_mono' measurableSet_Icc
      intro u hu
      have us : u ∈ Icc (0:ℝ) s := ⟨hu.1,hu.2.trans ht.2⟩
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro j _
      split
      · exact le_rfl
      exact mul_le_mul_right (add_le_add (ih i u us) (ih j u us)) _
  intro U a b c
  exact finish _ (matrix_comparison dom a b c hs hl kx eq)

/-- Proposition p:outside, with the choices Z, d, A, n in manuscript order. -/
theorem outside (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ α ε : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100)
    {β γ C c : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) (hC : 0 < C) (hc : 0 < c)
    (hz' : 10*p.lam ≤ ζ) (hal : 0 < α) (he : 0 < ε) (hes : ε < min α (p.chi/5)/100) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size g b
    let σ := p.chi/5
    let M := ⌈40/σ⌉₊
    α*(R:ℝ) < 1 →
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, 0 < d → d ≤ 1 →
    ∃ Amax : ℝ, 0 < Amax ∧ ∀ A : ℝ, 0 < A → A ≤ Amax → ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ C A c P)
      (hq : Prefix B p β γ C A c Q) (F : Finset (Sym2 (Fin n))) (H : Full n),
      let f := labels hn (prefix_info hp).1
      let g' := labels hn (prefix_info hq).1
      let N := (n:ℝ)
      let s := min P.t₁ Q.t₁
      let ker := kernels f g'
      let r : Rules (Fin n) := ⟨H,F,regularEdges p f g',⌈d*Real.log N⌉₊,M,K,g,δ⟩
      Selected K g R δ α ε ζ d Z N F H (total B A f) (stamps B A f) →
      Selected K g R δ α ε ζ d Z N F H (total B A g') (stamps B A g') →
      ¬ Test (· < ·) ⊤ (qtime B A f) (total B A f) k (N^(-a)) (N^b) (N^(-2*a)) →
      ¬ Test (· < ·) ⊤ (qtime B A g') (total B A g') k (N^(-a)) (N^b) (N^(-2*a)) →
      Outside r ker s N α σ := by
  intro g R k σ M ar
  filter_upwards [proposition_3_2_outside B p hk hd hd' hu ha hab hb hz hβ hβγ hγ hC hc hz' hal he hes ar]
    with Z h
  intro d dp du
  obtain ⟨Amax,pos,a⟩ := h d dp du
  refine ⟨Amax,pos,?_⟩
  intro A ap au
  filter_upwards [a A ap au] with n use
  intro hn P Q hp hq F H f g' N s ker r x y tx ty
  obtain ⟨L,hl,kx⟩ := physical_bounded hn hp hq
  have hs : 0 ≤ s := le_min (prefix_info hp).2.2.1 (prefix_info hq).2.2.1
  have su : s ≤ 1 := (min_le_left ..).trans ((prefix_info hp).2.2.2.trans B.hT_le_one)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have mk : ∀ e, Measurable (ker e) := fun e =>
    (minimum_cost np (by norm_num : (0:ℝ) ≤ 2) hs
      (regular (f e) (prefix_info hp).2.1 (min_le_left ..))
      (regular (g' e) (prefix_info hq).2.1 (min_le_right ..))).1
  exact solve_outside su hs hl kx mk (use hn P Q hp hq F H x y tx ty)

end
end CoulombR3.Section3.Exterior


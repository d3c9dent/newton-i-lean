import CoulombR3.Section3.DiagonalIntegral
import CoulombR3.Section3.ExternalSolution
open Filter SimpleGraph Set MeasureTheory
open scoped Classical ENNReal
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 400000
variable {V : Type} {m : ℕ}
private lemma lintegral_biUnion_finset_le' {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ) ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (MeasureTheory.lintegral_union_le f (t a) _).trans (add_le_add le_rfl ih)




lemma adj_sum (w : Sym2 V → Fin m → ℝ) (h : ∀ e i, 0 ≤ w e i) (e : Sym2 V) :
    ∑ i, (w e i + prevWeight w e i) ≤ 2 * ∑ i, w e i := by
  rw [Finset.sum_add_distrib,two_mul]
  apply add_le_add le_rfl
  let S := Finset.univ.filter (fun i : Fin m => 0 < i.val)
  let f : Fin m → Fin m := fun i => ⟨i.val-1,by omega⟩
  have inj : InjOn f ↑S := by
    intro i hi j hj eq
    have a := (Finset.mem_filter.mp hi).2
    have b := (Finset.mem_filter.mp hj).2
    have c : i.val-1 = j.val-1 := congrArg Fin.val eq
    exact Fin.ext (by omega)
  apply le_trans (b := ∑ i ∈ S.image f, w e i)
  · rw [Finset.sum_image inj,show S = _ from rfl,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    simp only [prevWeight,f]
    split <;> simp_all only [le_refl]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h e i)

variable [Fintype V]
lemma bin_mass (w v : Sym2 V → Fin m → ℝ) (hw : ∀ e i, 0 ≤ w e i)
    (hv : ∀ e i, 0 ≤ v e i) (e : Sym2 V) (k : ℝ → ℝ≥0∞) (bin : ℝ → Fin m)
    {s L : ℝ} (hl : 0 ≤ L)
    (sec : ∀ i, (∫⁻ t in Icc 0 s ∩ bin ⁻¹' {i}, k t) ≤ ENNReal.ofReal
      (L * Real.sqrt ((w e i + prevWeight w e i) * (v e i + prevWeight v e i)))) :
    (∫⁻ t in Icc 0 s, k t) ≤ ENNReal.ofReal
      (2 * L * Real.sqrt ((∑ i, w e i) * (∑ i, v e i))) := by
  let I := fun i => Icc 0 s ∩ bin ⁻¹' {i}
  have cov : Icc 0 s ⊆ ⋃ i ∈ Finset.univ, I i := by
    intro t ht
    exact mem_iUnion₂.mpr ⟨bin t,Finset.mem_univ _,ht,rfl⟩
  refine (lintegral_mono_set cov).trans ((lintegral_biUnion_finset_le' _ I k).trans
    ((Finset.sum_le_sum (fun i _ => sec i)).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have a (i : Fin m) (_ : i ∈ Finset.univ) := add_nonneg (hw e i) (prevWeight_nonneg hw e i)
  have b (i : Fin m) (_ : i ∈ Finset.univ) := add_nonneg (hv e i) (prevWeight_nonneg hv e i)
  apply (mul_le_mul_of_nonneg_left (sum_sqrt_mul_le_sqrt_mul_sum _ _ _ a b) hl).trans
  have t := Real.sqrt_le_sqrt (mul_le_mul (adj_sum w hw e) (adj_sum v hv e)
    (Finset.sum_nonneg b) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hw e i)))
  rw [mul_mul_mul_comm (2:ℝ) _ 2 _,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2*2),Real.sqrt_mul_self (by norm_num)] at t
  exact (mul_le_mul_of_nonneg_left t hl).trans (by ring_nf; exact le_rfl)

structure Slot (s : ℝ) where
  times : Set ℝ
  measurable : MeasurableSet times
  offset : ℝ
  rev : Bool
  valid : MapsTo (fun t => if rev then offset - t else t + offset) times (Icc 0 s)

variable {s : ℝ}

def Slot.clock (u : Slot s) (t : ℝ) := if u.rev then u.offset - t else t + u.offset
def Slot.inverse (u : Slot s) (t : ℝ) := if u.rev then u.offset - t else t - u.offset
def Slot.pull (u : Slot s) (k : ℝ → ℝ≥0∞) := u.times.indicator (k ∘ u.clock)

lemma Slot.law (u : Slot s) : MeasurePreserving u.clock volume volume ∧
    ∀ x y, |u.clock x - u.clock y| = |x-y| := by
  unfold clock
  by_cases h : u.rev = true
  · simpa [h] using (axis_choices u.offset).2
  simpa [h] using (axis_choices u.offset).1

lemma Slot.bound (u : Slot s) (k : ℝ → ℝ≥0∞) (hk : Measurable k) (z S : ℝ) :
    Measurable (u.pull k) ∧
    (∫⁻ t in Icc 0 S, u.pull k t) ≤ (∫⁻ t in Icc 0 s, k t) ∧
    (∫⁻ t in Icc 0 S, ENNReal.ofReal |t-u.inverse z| * u.pull k t) ≤
      ∫⁻ t in Icc 0 s, ENNReal.ofReal |t-z| * k t := by
  refine ⟨(hk.comp u.law.1.measurable).indicator u.measurable,?_,?_⟩
  · rw [← lintegral_indicator measurableSet_Icc,← lintegral_indicator measurableSet_Icc,
      ← u.law.1.lintegral_comp (hk.indicator measurableSet_Icc)]
    apply lintegral_mono
    intro x
    by_cases a : x ∈ u.times
    · have b : u.clock x ∈ Icc 0 s := u.valid a
      by_cases c : x ∈ Icc 0 S <;> simp [pull,a,b,c]
    by_cases c : x ∈ Icc 0 S <;> simp [pull,a,c]
  have h := axis_moment u.law.1 u.law.2 k hk u.measurable measurableSet_Icc u.valid (u.inverse z)
  have eq : u.clock (u.inverse z) = z := by unfold clock inverse; split <;> ring
  rw [eq,← lintegral_indicator u.measurable] at h
  apply le_trans _ h
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro t
  by_cases a : t ∈ u.times <;> by_cases b : t ∈ Icc 0 S <;> simp [pull,a,b]

def SeriesBound (u : Sym2 V → Slot s) (K : Sym2 V → ℝ → ℝ≥0∞)
    (S T : ℝ) (R : ℕ) (D : Finset (Sym2 V)) (w : Sym2 V → ℝ) (Cm L : ℝ)
    (E : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop) (allowed : (D → ℕ) → Prop) : Prop :=
    (∑' r : {r : D → ℕ // allowed r}, fixedRepWeightedSum D E
      (fun e => (u e).pull (K e)) S r.val) ≤
      2 * 2^D.card * (ENNReal.ofReal (Real.exp (4*Cm)))^D.card *
      (((ENNReal.ofReal L)^D.card * ∏ e ∈ D, ENNReal.ofReal (w e)) *
        ENNReal.ofReal ((max 1 T)^R * walkLn R D.card T))

lemma slot_support {Cm L : ℝ} (cm : 1 ≤ Cm) (hl : 0 ≤ L)
    (u : Sym2 V → Slot s) (K : Sym2 V → ℝ → ℝ≥0∞) (mk : ∀ e, Measurable (K e))
    (z : Sym2 V → ℝ) (S T : ℝ) (hS : 0 ≤ S) (hT : S ≤ T)
    (R : ℕ) (D : Finset (Sym2 V)) (w : Sym2 V → ℝ)
    (mom : ∀ e ∈ D, edgeMoment K z s e ≤ ENNReal.ofReal Cm)
    (mass : ∀ e, (∫⁻ t in Icc 0 s, K e t) ≤ ENNReal.ofReal (L * w e))
    (E : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop) (allowed : (D → ℕ) → Prop) :
    SeriesBound u K S T R D w Cm L E allowed := by
  unfold SeriesBound
  have law (e) := (u e).bound (K e) (mk e) (z e) S
  let k := fun e => (u e).pull (K e)
  let τ := fun e => (u e).inverse (z e)
  have first (e) (he : e ∈ D) : edgeMoment k τ S e ≤ ENNReal.ofReal Cm :=
    (law e).2.2.trans (mom e he)
  have fin (e) (he : e ∈ D) := ne_of_lt ((first e he).trans_lt ENNReal.ofReal_lt_top)
  apply (fixed_support D R E allowed k (fun e => (law e).1) τ hS hT fin).trans
  apply mul_le_mul'
  · apply mul_le_mul' le_rfl
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro e he
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (first e he)
    rw [ENNReal.toReal_ofReal (zero_le_one.trans cm)] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  apply mul_le_mul' _ le_rfl
  rw [← Finset.prod_const,← Finset.prod_mul_distrib,← Finset.prod_coe_sort D]
  apply Finset.prod_le_prod
  intro e _
  apply (law e.val).2.1.trans
  rw [← ENNReal.ofReal_mul hl]
  exact mass e.val

theorem physical_mass (B : ExtendedBackground) (p : LocalTestParams)
    {β γ C c : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ C A c P)
      (hq : Prefix B p β γ C A c Q),
    let f := labels hn (prefix_info hp).1
    let g := labels hn (prefix_info hq).1
    ∀ x, (∫⁻ t in Icc 0 (min P.t₁ Q.t₁), kernels f g x t) ≤
      ENNReal.ofReal (2*(Cs*A*Real.log n) * Real.sqrt (total B A f x * total B A g x)) := by
  obtain ⟨Cs,cs,sec⟩ := block_secant B.toVlasovBackground β
  refine ⟨Cs,cs,?_⟩
  intro A ha
  obtain ⟨n₂,views⟩ := prefix_views B p hβ hβγ hγ hC hc ha
  filter_upwards [eventually_ge_atTop n₂] with n n2
  intro hn P Q hp hq f g x
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have lp := log_pos_of_three_le h3
  obtain ⟨nn,sum,prev⟩ := stamp_law hp h3 ha f
  obtain ⟨nn',sum',prev'⟩ := stamp_law hq h3 ha g
  have s0 := le_min (prefix_info hp).2.2.1 (prefix_info hq).2.2.1
  have st := (min_le_left P.t₁ Q.t₁).trans (prefix_info hp).2.2.2
  have h := bin_mass _ _ nn nn' x (kernels f g x) (wordBin B.T h3)
    (s := min P.t₁ Q.t₁) (L := Cs*A*Real.log n) (by positivity) (by
      intro l
      rw [← prev,← prev']
      exact sec h3 ha st (f x) (g x)
        (views n n2 P hp (f x) _ s0 (min_le_left ..))
        (views n n2 Q hq (g x) _ s0 (min_le_right ..)) l)
  rw [sum,sum'] at h
  exact h

def PhysicalBound {n : ℕ} {P Q : GroupSystem n} (B : ExtendedBackground) (A Cm Cs : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (g : Sym2 (Fin n) → LocalEdge Q) : Prop :=
    ∀ (u : Sym2 (Fin n) → Slot (min P.t₁ Q.t₁)) (S T : ℝ), 0 ≤ S → S ≤ T →
    ∀ (R : ℕ) (D : Finset (Sym2 (Fin n))), (∀ e ∈ D, e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) →
    ∀ (E : ∀ {l : ℕ}, (Fin l → Sym2 (Fin n)) → Prop) (allowed : (D → ℕ) → Prop),
    SeriesBound u (kernels f g) S T R D (fun e => Real.sqrt (total B A f e * total B A g e))
      Cm (2*(Cs*A*Real.log n)) E allowed

theorem physical_fixed_support (B : ExtendedBackground) (p : LocalTestParams)
    {β γ C c : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ Cm Cs : ℝ, 1 ≤ Cm ∧ 0 < Cs ∧ ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ C A c P)
      (hq : Prefix B p β γ C A c Q),
    let f := labels hn (prefix_info hp).1
    let g := labels hn (prefix_info hq).1
    PhysicalBound B A Cm Cs f g := by
  obtain ⟨Cm,cm,mom⟩ := prefix_moments B p hβ hβγ hγ hC hc (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨Cs,cs,sec⟩ := physical_mass B p hβ hβγ hγ hC hc
  refine ⟨Cm,Cs,cm,cs,?_⟩
  intro A ha
  obtain ⟨n₁,moments⟩ := mom A ha
  filter_upwards [eventually_ge_atTop n₁,sec A ha] with n n1 n2
  intro hn P Q hp hq f g
  unfold PhysicalBound
  intro u S T hS hT R D edges E allowed
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have lp := log_pos_of_three_le h3
  have wm : WordMoments ⊤ (regularEdges p f g) n (p.chi/5) (min P.t₁ Q.t₁) Cm
      (kernels f g) := moments n n1 hn P Q hp hq
  obtain ⟨z,hz⟩ := wm.2.2
  have result := slot_support cm (by positivity : 0 ≤ 2*(Cs*A*Real.log n)) u (kernels f g) wm.2.1 z S T hS hT R D
    (fun e => Real.sqrt (total B A f e * total B A g e))
    (fun e he => (hz e (edges e he)).2.2) (n2 hn P Q hp hq) E allowed
  exact result
end
end CoulombR3.Section3.Diagonal

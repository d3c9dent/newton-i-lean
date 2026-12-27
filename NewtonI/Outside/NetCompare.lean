import NewtonI.Outside.Major
import CoulombR3.Section3.ExternalBackward

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Outside.Network
open CoulombR3.Section3 CoulombR3.Section3.Exterior
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k t : ℝ} {i y : Fin A.n}
variable {P : Ranks} {H₀ : (Complete A.n).Subgraph} {d ξ : ℝ} {M : ℕ} {deep : Bool}
variable {e : Sym2 (Fin A.n)}

lemma not_linked_edge (hl : ¬ (R.scheme S P H₀ d M ξ deep).linked i) (hy : i ≠ y) :
    s(i,y) ∉ R.binarySet :=
  fun hb => hl ⟨y,hy,hb⟩

lemma star_inj {y₁ y₂ : Fin A.n} (h₁ : y₁ ≠ i) (_h₂ : y₂ ≠ i)
    (he : s(i,y₁) = s(i,y₂)) : y₁ = y₂ := by
  rcases Sym2.eq_iff.mp he with h|h
  · exact h.2
  · exact (h₁ h.2).elim

lemma star_image :
    (Finset.univ.erase i).image (fun y => s(i,y)) =
      Finset.univ.filter fun e : Sym2 (Fin A.n) => i ∈ e ∧ ¬ e.IsDiag := by
  ext e
  simp only [Finset.mem_image,Finset.mem_erase,Finset.mem_univ,true_and,Finset.mem_filter]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Sym2.mem_mk_left _ _,fun hd => hy.1 (Sym2.mk_isDiag_iff.mp hd).symm⟩
  · intro h
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp h.1
    refine ⟨y,⟨?_,trivial⟩,rfl⟩
    intro hiy
    exact h.2 (by rw [← hiy]; exact Sym2.mk_isDiag_iff.mpr rfl)

lemma singleton_next (hl : ¬ (R.scheme S P H₀ d M ξ deep).linked i) (hy : i ≠ y) :
    (R.scheme S P H₀ d M ξ deep).net.next i s(i,y) = {i,y} := by
  ext j
  simp only [Network.next,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    have hm := h.2
    unfold Scheme.move at hm
    obtain ⟨_,hm⟩ := hm
    rcases hm with hm|hm
    · obtain ⟨z,hz,he,hj⟩ := hm.2
      rcases Sym2.eq_iff.mp he with h'|h'
      · rcases hj with hj|hj
        · exact Or.inl hj
        · exact Or.inr (hj.trans h'.2.symm)
      · exact (hy h'.2.symm).elim
    · obtain ⟨v,hv,hb,_⟩ := hm
      exact (hl ⟨v,hv,hb⟩).elim
  · intro hj
    refine ⟨?_,?_⟩
    · simp [Sym2.mem_iff,hj]
    · refine ⟨R.not_linked_edge S hl hy,?_⟩
      left
      refine ⟨hl,y,hy,rfl,?_⟩
      rcases hj with hj|hj
      · exact Or.inl hj
      · exact Or.inr hj

lemma next_diag (hd : e.IsDiag) :
    (R.scheme S P H₀ d M ξ deep).net.next i e = ∅ := by
  ext j
  simp only [Network.next,Finset.mem_filter,Finset.notMem_empty,iff_false]
  intro h
  have hm := h.2
  unfold Scheme.move at hm
  obtain ⟨_,hm⟩ := hm
  rcases hm with hm|hm
  · obtain ⟨z,hz,he,_⟩ := hm.2
    have hd' : s(i,z).IsDiag := he ▸ hd
    exact hz (Sym2.mk_isDiag_iff.mp hd')
  · obtain ⟨_,_,_,x,_,hx,he⟩ := hm
    have hd' : s(x,j).IsDiag := he ▸ hd
    exact hx (Sym2.mk_isDiag_iff.mp hd')

lemma next_off (hl : ¬ (R.scheme S P H₀ d M ξ deep).linked i) (hi : i ∉ e) :
    (R.scheme S P H₀ d M ξ deep).net.next i e = ∅ := by
  ext j
  simp only [Network.next,Finset.mem_filter,Finset.notMem_empty,iff_false]
  intro h
  have hm := h.2
  unfold Scheme.move at hm
  obtain ⟨_,hm⟩ := hm
  rcases hm with hm|hm
  · obtain ⟨z,_,he,_⟩ := hm.2
    exact hi (by rw [he]; exact Sym2.mem_mk_left _ _)
  · obtain ⟨v,hv,hb,_⟩ := hm
    exact hl ⟨v,hv,hb⟩

lemma singleton_advance (hl : ¬ (R.scheme S P H₀ d M ξ deep).linked i)
    (X : Signal (Fin A.n))
    (mx : ∀ j, AEMeasurable (X j) (volume.restrict (Icc 0 t))) :
    (R.scheme S P H₀ d M ξ deep).net.advance (R.word S k) X i t =
      ∑ j : Fin A.n, if i = j then 0 else
        ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) *
          (R.word S k s(i,j) u * (X i u + X j u)) := by
  unfold Network.advance
  have hp : (R.scheme S P H₀ d M ξ deep).net.pay i = 1 := by
    simp [Scheme.net,hl]
  rw [hp,one_mul]
  let f := fun e : Sym2 (Fin A.n) =>
    ∑ j ∈ (R.scheme S P H₀ d M ξ deep).net.next i e,
      oneStep (R.word S k) X e j t
  have hz : ∀ e, i ∉ e ∨ e.IsDiag → f e = 0 := by
    intro e he
    unfold f
    rcases he with he|he
    · simp [next_off R S hl he]
    · simp [next_diag R S he]
  have hsum : ∑ e, f e = ∑ y ∈ Finset.univ.erase i, f s(i,y) := by
    have hfil : ∑ e, f e =
        ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin A.n) => i ∈ e ∧ ¬ e.IsDiag), f e := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro e _ he
      have : i ∉ e ∨ e.IsDiag := by
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at he
        tauto
      exact hz e this
    rw [hfil,← star_image (i:=i),Finset.sum_image]
    intro y₁ hy₁ y₂ hy₂ he
    exact star_inj (Finset.ne_of_mem_erase hy₁) (Finset.ne_of_mem_erase hy₂) he
  rw [hsum]
  have herase : ∑ y ∈ Finset.univ.erase i, f s(i,y) =
      ∑ y : Fin A.n, if i = y then 0 else f s(i,y) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp
    refine Finset.sum_congr rfl fun y hy => ?_
    have : i ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp [this]
  rw [herase]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · simp
  · unfold f
    have hji : i ≠ j := fun h => hij h
    rw [R.singleton_next S hl hji,Finset.sum_pair hji]
    unfold oneStep
    rw [← lintegral_add_left']
    · refine lintegral_congr fun u => ?_
      ring
    · exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).aemeasurable.mul
        ((R.word_meas S k _).aemeasurable.mul (mx i)))

lemma singleton_sub_net (hk : 1 ≤ k)
    (U : R.Exterior S H₀) (hi : i ∉ H₀.verts)
    (hl : ¬ (R.scheme S P H₀ d M ξ deep).linked i)
    (ht : t ∈ R.commonSet S) :
    ‖U.z i t‖ₑ ≤
      (R.scheme S P H₀ d M ξ deep).net.advance (R.word S k)
        (fun j u => ‖U.z j u‖ₑ) i t := by
  refine (Exterior.singleton_sub R S U hk hi ht).trans ?_
  have mx : ∀ j, AEMeasurable (fun u => ‖U.z j u‖ₑ) (volume.restrict (Icc 0 t)) :=
    fun j => ((Exterior.aemeas_z R S U j).mono_set (Icc_subset_Icc_right ht.2)).enorm
  rw [R.singleton_advance S hl _ mx]
  have hmeas : ∀ j, AEMeasurable (fun u =>
      if i = j then 0 else
        ENNReal.ofReal (t-u) * (R.word S k s(i,j) u * (‖U.z i u‖ₑ + ‖U.z j u‖ₑ)))
      (volume.restrict (Icc 0 t)) := by
    intro j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij,↓reduceIte]
      refine AEMeasurable.mul ?_ (AEMeasurable.mul (R.word_meas S k _).aemeasurable
        ((mx i).add (mx j)))
      exact (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).aemeasurable
  have hpull :
      (∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) *
          ∑ j : Fin A.n, if i = j then 0 else
            R.word S k s(i,j) u * (‖U.z i u‖ₑ + ‖U.z j u‖ₑ)) =
        ∫⁻ u in Icc (0:ℝ) t, ∑ j : Fin A.n,
          if i = j then 0 else
            ENNReal.ofReal (t-u) * (R.word S k s(i,j) u * (‖U.z i u‖ₑ + ‖U.z j u‖ₑ)) := by
    refine lintegral_congr fun u => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_add]
  rw [hpull, lintegral_finsetSum' _ fun j _ => hmeas j]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · simp
  · exact le_rfl

lemma exterior_bdd (U : R.Exterior S H₀) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ i t, t ∈ R.commonSet S → ‖U.z i t‖ ≤ Y := by
  have h (i : Fin A.n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ R.commonSet S, ‖U.z i t‖ ≤ C := by
    by_cases hi : i ∈ H₀.verts
    · refine ⟨1, by norm_num, fun t ht => U.inside i hi t ht⟩
    · obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
        (Exterior.cz_ext (R := R) (S := S) U hi).norm
      refine ⟨max 0 C,le_max_left _ _,fun t ht =>
        (hC (mem_image_of_mem _ ht)).trans (le_max_right _ _)⟩
  choose C hC hb using h
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,?_⟩
  intro i t ht
  exact (hb i t ht).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

lemma pay_le (hξ : 0 ≤ ξ) (i : Fin A.n) :
    (R.scheme S P H₀ d M ξ deep).net.pay i ≤ ENNReal.ofReal (R.N^(6*ξ)) := by
  simp only [Scheme.net]
  split_ifs
  · exact le_rfl
  · exact ENNReal.one_le_ofReal.mpr (R.gain_one hξ)

lemma advance_diff (hξ : 0 ≤ ξ) (hk : 0 ≤ k)
    {L Y : ℝ} (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (hb : ∀ e u, u ∈ R.commonSet S → R.word S k e u ≤ ENNReal.ofReal L)
    {X Z : Signal (Fin A.n)} {d0 : ℕ}
    (mZ : ∀ j, AEMeasurable (Z j) (volume.restrict (Icc 0 t)))
    (h : ∀ j u, u ∈ R.commonSet S → X j u ≤ Z j u +
      CoulombR3.Section3.Exterior.tail (R.N^(6*ξ) * (Fintype.card (Sym2 (Fin A.n)):ℝ) * 2 * L) Y d0 u)
    (i : Fin A.n) (ht : t ∈ R.commonSet S) :
    (R.scheme S P H₀ d M ξ deep).net.advance (R.word S k) X i t ≤
      (R.scheme S P H₀ d M ξ deep).net.advance (R.word S k) Z i t +
        CoulombR3.Section3.Exterior.tail (R.N^(6*ξ) * (Fintype.card (Sym2 (Fin A.n)):ℝ) * 2 * L) Y (d0+1) t := by
  let G := R.N^(6*ξ)
  let nE := (Fintype.card (Sym2 (Fin A.n)):ℝ)
  let Cst := G * nE * 2 * L
  have hG : 0 ≤ G := Real.rpow_nonneg R.nn.le _
  have hC : 0 ≤ Cst := by unfold Cst nE; positivity
  unfold Network.advance
  have hpay := R.pay_le S hξ (P:=P) (H₀:=H₀) (d:=d) (M:=M) (deep:=deep) i
  have hstep : ∀ e j, j ∈ (R.scheme S P H₀ d M ξ deep).net.next i e →
      oneStep (R.word S k) X e j t ≤
        oneStep (R.word S k) Z e j t +
          ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal L *
            CoulombR3.Section3.Exterior.tail Cst Y d0 u := by
    intro e j _
    unfold oneStep
    rw [← lintegral_add_left']
    · refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
      have hu' : u ∈ R.commonSet S := ⟨hu.1,hu.2.trans ht.2⟩
      have hgap : ENNReal.ofReal (t-u) ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (by linarith [ht.2,hu.1,R.common_short S])
      have hmul : ENNReal.ofReal (t-u) * (R.word S k e u * X j u) ≤
          ENNReal.ofReal (t-u) * (R.word S k e u * Z j u) +
            ENNReal.ofReal L * CoulombR3.Section3.Exterior.tail Cst Y d0 u := by
        refine (mul_le_mul_right (mul_le_mul_right (h j u hu') (R.word S k e u))
          (ENNReal.ofReal (t-u))).trans ?_
        rw [mul_add,mul_add]
        refine add_le_add le_rfl ?_
        have h1 : ENNReal.ofReal (t-u) * (R.word S k e u *
            CoulombR3.Section3.Exterior.tail Cst Y d0 u) ≤
            1 * (ENNReal.ofReal L * CoulombR3.Section3.Exterior.tail Cst Y d0 u) :=
          mul_le_mul' hgap (mul_le_mul' (hb e u hu') le_rfl)
        simpa using h1
      exact hmul
    · exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).aemeasurable.mul
        ((R.word_meas S k e).aemeasurable.mul (mZ j)))
  let err := ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal L *
    CoulombR3.Section3.Exterior.tail Cst Y d0 u
  have hsum :
      ∑ e, ∑ j ∈ (R.scheme S P H₀ d M ξ deep).net.next i e,
          oneStep (R.word S k) X e j t ≤
        ∑ e, ∑ j ∈ (R.scheme S P H₀ d M ξ deep).net.next i e,
          oneStep (R.word S k) Z e j t +
        (Fintype.card (Sym2 (Fin A.n)):ℝ≥0∞) * 2 * err := by
    have h1 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
      Finset.sum_le_sum fun j hj => hstep e j hj
    refine h1.trans ?_
    simp_rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    have h2 : ∀ e, ∑ _j ∈ (R.scheme S P H₀ d M ξ deep).net.next i e, err ≤ 2 * err := by
      intro e
      have hcard : ((R.scheme S P H₀ d M ξ deep).net.next i e).card ≤ 2 :=
        Network.next_two _ (Finset.filter_subset _ _)
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast hcard) _
    refine (Finset.sum_le_sum fun e _ => h2 e).trans ?_
    have heq : ∑ _e : Sym2 (Fin A.n), (2:ℝ≥0∞) * err =
        (Fintype.card (Sym2 (Fin A.n)):ℝ≥0∞) * 2 * err := by
      simp [Finset.sum_const,nsmul_eq_mul]
      ac_rfl
    exact heq.le
  have hpay' : (R.scheme S P H₀ d M ξ deep).net.pay i *
      (∑ e, ∑ j ∈ (R.scheme S P H₀ d M ξ deep).net.next i e,
          oneStep (R.word S k) X e j t) ≤
      (R.scheme S P H₀ d M ξ deep).net.pay i *
        (∑ e, ∑ j ∈ (R.scheme S P H₀ d M ξ deep).net.next i e,
            oneStep (R.word S k) Z e j t) +
      ENNReal.ofReal G * ((Fintype.card (Sym2 (Fin A.n)):ℝ≥0∞) * 2 * err) := by
    refine (mul_le_mul_right hsum _).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_left hpay _)
  refine hpay'.trans (add_le_add le_rfl ?_)
  have hconst :
      ENNReal.ofReal G * ((Fintype.card (Sym2 (Fin A.n)):ℝ≥0∞) * 2 * err) =
        ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal Cst *
          CoulombR3.Section3.Exterior.tail Cst Y d0 u := by
    change ENNReal.ofReal G * ((Fintype.card (Sym2 (Fin A.n)):ℝ≥0∞) * 2 *
        ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal L *
          CoulombR3.Section3.Exterior.tail Cst Y d0 u) = _
    have hLtop : ENNReal.ofReal L ≠ ⊤ := ENNReal.ofReal_ne_top
    have hGtop : ENNReal.ofReal G ≠ ⊤ := ENNReal.ofReal_ne_top
    have hassoc :
        ENNReal.ofReal G * ((Fintype.card (Sym2 (Fin A.n)):ℝ≥0∞) * 2 *
          ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal L *
            CoulombR3.Section3.Exterior.tail Cst Y d0 u) =
          (ENNReal.ofReal G * (Fintype.card (Sym2 (Fin A.n)):ℝ≥0∞) * 2 * ENNReal.ofReal L) *
            ∫⁻ u in Icc (0:ℝ) t, CoulombR3.Section3.Exterior.tail Cst Y d0 u := by
      have hpullL :
          (∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal L *
            CoulombR3.Section3.Exterior.tail Cst Y d0 u) =
            ENNReal.ofReal L *
              ∫⁻ u in Icc (0:ℝ) t, CoulombR3.Section3.Exterior.tail Cst Y d0 u :=
        lintegral_const_mul' _ _ hLtop
      rw [hpullL]
      ac_rfl
    have hne : ENNReal.ofReal G * (Fintype.card (Sym2 (Fin A.n)):ℝ≥0∞) * 2 * ENNReal.ofReal L ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hGtop ?_) ?_) hLtop
      · exact ENNReal.natCast_ne_top _
      · exact ENNReal.ofNat_ne_top
    rw [hassoc, ← lintegral_const_mul'
      (ENNReal.ofReal G * (Fintype.card (Sym2 (Fin A.n)):ℝ≥0∞) * 2 * ENNReal.ofReal L)
      _ hne]
    refine lintegral_congr fun u => ?_
    unfold Cst nE
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hG,ENNReal.ofReal_natCast]
    ring_nf
    simp [ENNReal.ofReal_ofNat]
  rw [hconst,CoulombR3.Section3.Exterior.tail_step hC hY ht.1]

/-- Picard comparison of a signed exterior solution with the network,
assuming every exterior label satisfies the network advance inequality. -/
theorem exterior_le_sol (hξ : 0 ≤ ξ) (hk : 0 ≤ k)
    (U : R.Exterior S H₀)
    (hsub : ∀ i, i ∉ H₀.verts → ∀ t ∈ R.commonSet S,
      ‖U.z i t‖ₑ ≤ (R.scheme S P H₀ d M ξ deep).net.advance (R.word S k)
        (fun j u => ‖U.z j u‖ₑ) i t) :
    ∀ i t, t ∈ R.commonSet S →
      ‖U.z i t‖ₑ ≤ (R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) i t := by
  obtain ⟨L,hL,hb⟩ := R.word_bdd S hk
  obtain ⟨Y,hY,hbd⟩ := R.exterior_bdd S U
  let Cst := R.N^(6*ξ) * (Fintype.card (Sym2 (Fin A.n)):ℝ) * 2 * L
  have hC : 0 ≤ Cst := by
    have : 0 ≤ R.N^(6*ξ) := Real.rpow_nonneg R.nn.le _
    positivity
  have step (d0 : ℕ) (x : Fin A.n) (u : ℝ) (hu : u ∈ R.commonSet S) :
      ‖U.z x u‖ₑ ≤ (R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) x u +
        CoulombR3.Section3.Exterior.tail Cst Y d0 u := by
    induction d0 generalizing x u with
    | zero =>
      have : ‖U.z x u‖ₑ ≤ ENNReal.ofReal Y := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hbd x u hu)
      exact this.trans (by simp [CoulombR3.Section3.Exterior.tail])
    | succ d0 ih =>
      by_cases hx : x ∈ H₀.verts
      · have h1 : ‖U.z x u‖ₑ ≤ 1 := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (U.inside x hx u hu)
        have hsol : (R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) x u = 1 :=
          Network.inside _ (R.word S k) (by simpa [Scheme.net,scheme,rules] using hx) u
        exact h1.trans (by rw [hsol]; exact le_self_add)
      have hx' : x ∉ (R.scheme S P H₀ d M ξ deep).net.measured := by
        simpa [Scheme.net,scheme,rules] using hx
      rw [(R.scheme S P H₀ d M ξ deep).net.eq_sol (fun l => R.word_meas S k l) hx']
      refine (hsub x hx u hu).trans ?_
      have msol : ∀ j, AEMeasurable
          ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) j)
          (volume.restrict (Icc 0 u)) :=
        fun j => ((R.scheme S P H₀ d M ξ deep).net.sol_meas
          (fun l => R.word_meas S k l) j).aemeasurable
      refine (R.advance_diff S hξ hk hL hY hb msol (fun j v hv => ih j v hv) x hu).trans ?_
      exact add_le_add le_rfl le_rfl
  intro i t ht
  have lim : Tendsto (fun d0 => CoulombR3.Section3.Exterior.tail Cst Y d0 t) atTop (𝓝 0) := by
    simpa [CoulombR3.Section3.Exterior.tail] using ENNReal.tendsto_ofReal
      ((FloorSemiring.tendsto_pow_div_factorial_atTop (Cst*t)).const_mul Y)
  have hlim : Tendsto (fun d0 =>
      (R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) i t +
        CoulombR3.Section3.Exterior.tail Cst Y d0 t) atTop
      (𝓝 ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) i t)) := by
    simpa using lim.const_add ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) i t)
  exact ge_of_tendsto hlim (Eventually.of_forall fun d0 => step d0 i t ht)

end
end NewtonI.Physical.Trial

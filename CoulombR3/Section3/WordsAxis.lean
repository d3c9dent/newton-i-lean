import CoulombR3.Section3.WordsIntegral
open MeasureTheory Set SimpleGraph
open scoped Classical ENNReal
namespace CoulombR3.Section3
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : ℕ}

lemma axis_moment {φ : ℝ → ℝ} (mp : MeasurePreserving φ volume volume)
    (iso : ∀ x y, |φ x - φ y| = |x-y|) (f : ℝ → ℝ≥0∞) (mf : Measurable f)
    {I J : Set ℝ} (mi : MeasurableSet I) (mj : MeasurableSet J) (sub : MapsTo φ I J)
    (z : ℝ) :
    (∫⁻ t in I, ENNReal.ofReal |t-z| * f (φ t)) ≤
      ∫⁻ t in J, ENNReal.ofReal |t-φ z| * f t := by
  let F := fun t => ENNReal.ofReal |t-φ z| * f t
  have meas : Measurable F := by unfold F; fun_prop
  rw [← lintegral_indicator mj, ← mp.lintegral_comp (meas.indicator mj), ← lintegral_indicator mi]
  apply lintegral_mono
  intro t
  by_cases m : t ∈ I
  · simp only [indicator_of_mem m,indicator_of_mem (sub m),F,iso,le_refl]
  simp [m]

lemma axis_choices (u : ℝ) :
    (MeasurePreserving (fun x : ℝ => x+u) volume volume ∧ ∀ x y, |(x+u)-(y+u)| = |x-y|) ∧
    (MeasurePreserving (fun x : ℝ => u-x) volume volume ∧ ∀ x y, |(u-x)-(u-y)| = |x-y|) := by
  exact ⟨⟨measurePreserving_add_right volume u,by intros; ring_nf⟩,
    Measure.measurePreserving_sub_left volume u,fun x y => by rw [show u-x-(u-y)=y-x by ring,abs_sub_comm]⟩

def backwards (W : ForceWalk G l) : ForceWalk G l where
  verts i := W.verts i.rev
  edges i := W.edges i.rev
  hmem i := W.hmem _
  hstart i := by simpa only [Fin.rev_castSucc] using W.hend i.rev
  hend i := by simpa only [Fin.rev_succ] using W.hstart i.rev

lemma backwards_twice (W : ForceWalk G l) : backwards (backwards W) = W := by
  cases W; simp [backwards]

lemma backwards_support (W : ForceWalk G l) : (backwards W).support = W.support := by
  have eq (p : Sym2 V → Prop) : (∃ i : Fin l, p (W.edges i.rev)) ↔ ∃ i, p (W.edges i) :=
    ⟨fun ⟨i,h⟩ => ⟨_,h⟩,fun ⟨i,h⟩ => ⟨i.rev,by simpa⟩⟩
  ext
  · exact eq (fun e => _ ∈ e)
  · exact eq (fun e => e = _)

lemma reverse_gaps (v : List ℝ) : orderedGapProd v.reverse = orderedGapProd v := by
  have aux (a b : ℝ) (xs : List ℝ) :
      orderedGapProd ((b::xs).reverse ++ [a]) = |b-a| * orderedGapProd (b::xs).reverse := by
    induction xs generalizing b with
    | nil => simp [orderedGapProd,abs_sub_comm]
    | cons c cs ih =>
      have snoc (L : List ℝ) (x y : ℝ) :
          orderedGapProd (L ++ [x,y]) = |y-x| * orderedGapProd (L ++ [x]) := by
        clear ih
        induction L using List.twoStepInduction with
        | nil => simp [orderedGapProd]
        | singleton z => simp [orderedGapProd,mul_comm]
        | cons_cons z w zs _ recH =>
          simp only [List.cons_append,orderedGapProd]
          have h := recH w; simp only [List.cons_append] at h; rw [h]; ring
      rw [List.reverse_cons,List.append_assoc]
      simpa only [List.singleton_append,abs_sub_comm a b] using snoc (c::cs).reverse b a
  match v with
  | [] => simp
  | [a] => simp
  | a::b::xs =>
    rw [List.reverse_cons,aux,reverse_gaps (b::xs),orderedGapProd]

lemma reverse_time (t : Fin l → ℝ) :
    List.ofFn (fun i => t i.rev) = (List.ofFn t).reverse := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ' t,List.concat_eq_append,List.reverse_append]
    simpa [Fin.rev_succ] using congrArg (List.cons (t (Fin.last n))) (ih fun i => t i.castSucc)

def decreasing (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) (W : ForceWalk G l) :=
  ∫⁻ t in {t : Fin l → ℝ | (∀ i, t i ∈ Icc 0 s) ∧ Antitone t},
    (∏ j : Fin l, k (W.edges j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t))

set_option maxHeartbeats 800000 in
lemma reverse_weight (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) (W : ForceWalk G l) :
    decreasing k s W = walkWeight k s (backwards W) := by
  let σ : Equiv.Perm (Fin l) := Fin.revPerm
  let R := MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) σ
  have mp := volume_measurePreserving_piCongrLeft (fun _ : Fin l => ℝ) σ
  have eq (u : Fin l → ℝ) : R u = fun i => u i.rev := by
    ext a
    change Equiv.piCongrLeft (fun _ : Fin l => ℝ) σ u a = u (σ.symm a)
    simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin l => ℝ) σ u (σ.symm a)
  have seteq : {t : Fin l → ℝ | (∀ i, t i ∈ Icc 0 s) ∧ Antitone t} = R ⁻¹' orderedSimplex s l := by
    ext t
    rw [Set.mem_preimage,eq]
    constructor
    · rintro ⟨m,h⟩
      exact ⟨fun i => m _,fun i j le => h (Fin.rev_le_rev.mpr le)⟩
    rintro ⟨m,h⟩
    exact ⟨fun i => by simpa using m i.rev,fun i j le => by simpa using h (Fin.rev_le_rev.mpr le)⟩
  unfold decreasing walkWeight edgeWordWeight
  let F : (Fin l → ℝ) → ℝ≥0∞ := fun t =>
    (∏ j : Fin l, k (W.edges j.rev) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t))
  rw [seteq]
  apply Eq.trans _ (mp.setLIntegral_comp_preimage_emb R.measurableEmbedding F (orderedSimplex s l))
  apply setLIntegral_congr_fun ((orderedSimplex_measurableSet ..).preimage R.measurable)
  intro t _
  change _ = F (R t)
  rw [eq]
  unfold F
  rw [reverse_time,reverse_gaps]
  exact congrArg (fun a : ℝ≥0∞ => a * ENNReal.ofReal (orderedGapProd (List.ofFn t)))
    (Equiv.prod_comp σ (fun j => k (W.edges j) (t j))).symm

lemma reverse_admissible (D : G.Subgraph) (Reg : Set (Sym2 V)) (m M : ℕ) (W : ForceWalk G l) :
    backwards W ∈ AdmissibleWalks G D Reg m M l ↔ W ∈ AdmissibleWalks G D Reg m M l := by
  have cnt (e : Sym2 V) :
      (Finset.univ.filter fun i => (backwards W).edges i = e).card =
      (Finset.univ.filter fun i => W.edges i = e).card := by
    apply Finset.card_bij (fun i _ => i.rev)
    · intro i h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
    · intro i _ j _ h; exact Fin.rev_involutive.injective h
    intro j h
    exact ⟨j.rev,by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [backwards] using (Finset.mem_filter.mp h).2⟩,Fin.rev_rev _⟩
  simp only [AdmissibleWalks,Finset.mem_filter,Finset.mem_univ,backwards_support,cnt]

theorem reverse_sum (D : G.Subgraph) (Reg : Set (Sym2 V)) (m M : ℕ) (k : Sym2 V → ℝ → ℝ≥0∞)
    (s : ℝ) :
    (∑' l : ℕ, ∑ W ∈ AdmissibleWalks G D Reg m M l, decreasing k s W) =
    ∑' l : ℕ, ∑ W ∈ AdmissibleWalks G D Reg m M l, walkWeight k s W := by
  apply tsum_congr
  intro l
  apply Finset.sum_bij (fun W _ => backwards W)
  · exact fun W h => (reverse_admissible ..).mpr h
  · intro W _ Z _ h; simpa only [backwards_twice] using congrArg backwards h
  · exact fun W h => ⟨_,(reverse_admissible ..).mpr h,backwards_twice W⟩
  exact fun W _ => reverse_weight k s W

theorem word_prefactor {Cs A L T : ℝ} (cs : 0 < Cs) (ha : 0 < A) (hl : 1 ≤ L) (R k : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
    2 * (max 1 T)^R *
      (max 1 (2*(L*(1+Real.log n)^2) * max 1 ((Cs*A*Real.log n)⁻¹)))^(2*R*k) ≤
    (2 * (max 1 T)^R * (8*L)^(2*R*k)) * Real.log n ^ (4*R*k) := by
  have tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tend.eventually (Filter.eventually_ge_atTop 1),
    tend.eventually (Filter.eventually_ge_atTop (1/(Cs*A)))] with n h1 h2
  change 1 ≤ Real.log n at h1
  change 1/(Cs*A) ≤ Real.log n at h2
  have lo : 1 ≤ Cs*A*Real.log n := by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp h2
  rw [max_eq_left (inv_le_one_of_one_le₀ lo),mul_one,mul_assoc (2 * (max 1 T)^R) ((8*L)^(2*R*k)),
    show 4*R*k = 2*(2*R*k) by ring,pow_mul (Real.log n) 2,← mul_pow]
  have q : 1 ≤ Real.log n ^ 2 := one_le_pow₀ h1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (le_trans zero_le_one (le_max_left ..))
  apply max_le
  · nlinarith [mul_le_mul hl q (by norm_num) (by linarith : 0 ≤ L)]
  have h : (1+Real.log n)^2 ≤ 4 * Real.log n^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ L by linarith)]

theorem weighted_insertions
    (D : Finset (Sym2 V))
    (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (AllowedR : (D → ℕ) → Prop)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (τ : Sym2 V → ℝ) (s : ℝ)
    (z : Sym2 V → ℝ≥0∞) (hz : ∀ e ∈ D, z e ≠ ⊤)
    (hm_ne_top : ∀ e ∈ D, edgeMoment k τ s e ≠ ⊤)
    (P : (D → ℝ) → Prop) (hP_meas : MeasurableSet {t : D → ℝ | P t})
    (hP_realized : ∀ (r : D → ℕ) (E : Fin (D.card + ∑ e : D, r e) → Sym2 V)
      (K : D → Fin (D.card + ∑ e : D, r e)),
      AllowedR r → AllowedE E → IsValidRepConfig D r (D.card + ∑ e : D, r e) E K →
      ∀ t ∈ strictOrderedSimplex s (D.card + ∑ e : D, r e), t ∈ nearRegion D τ E K → P (t ∘ K)) :
    (∑' r : {r : D → ℕ // AllowedR r},
      (∏ e : D, z e.val ^ r.val e) * fixedRepWeightedSum D AllowedE k s r.val) ≤
      2 * (2 : ℝ≥0∞) ^ D.card *
        (∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * (z e * edgeMoment k τ s e).toReal))) *
        
        ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
          (∏ e : D, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D t) := by
  let I_kept : ℝ≥0∞ :=
    ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
      (∏ e : D, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D t)

  let m_val : D → ℝ≥0∞ := fun e => edgeMoment k τ s e.val
  let term : (D → ℕ) → ℝ≥0∞ := fun r =>
    2 * (2 : ℝ≥0∞) ^ D.card * I_kept *
      ∏ e : D, (4 * (z e.val * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞)
  -- Step 1: Bound each `r`-term via `summation_rule_fixed_reps` + `summation_rule_term_algebra`
  have hterm : ∀ r : {r : D → ℕ // AllowedR r},
      (∏ e : D, z e.val ^ r.val e) * fixedRepWeightedSum D AllowedE k s r.val ≤ term r.val := by
    intro ⟨r, hr⟩
    unfold fixedRepWeightedSum
    dsimp only [term]
    have hfix := summation_rule_fixed_reps D AllowedE r (D.card + ∑ e : D, r e) k hk τ s P hP_meas
      (fun E K hAE hvalid t ht hnear => hP_realized r E K hr hAE hvalid t ht hnear)
    apply le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hfix))
    let Z := fun e : D => z e.val
    have hpow2 : (2 : ℝ≥0∞) ^ (D.card + (∑ e : D, r e) + 1) =
        2 * (2 : ℝ≥0∞) ^ D.card * ∏ e : D, (2 : ℝ≥0∞) ^ (r e) := by
      have h1 : D.card + (∑ e : D, r e) + 1 = 1 + D.card + ∑ e : D, r e := by omega
      rw [h1, pow_add, pow_add, pow_one, Finset.prod_pow_eq_pow_sum]
    have hprod_comb :
        (∏ e : D, (2 : ℝ≥0∞) ^ (r e)) * (∏ e : D, (Z e) ^ (r e)) *
          (∏ e : D, (2 * m_val e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) =
        ∏ e : D, (4 * (Z e * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      simp only [div_eq_mul_inv]
      rw [← mul_assoc, ← mul_pow, ← mul_pow]
      congr 2
      have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
      rw [h4]
      ring
    apply le_of_eq
    rw [hpow2]
    change _ = 2 * (2:ℝ≥0∞)^D.card * I_kept *
      ∏ e : D, (4*(Z e*m_val e))^(r e) / ((r e).factorial : ℝ≥0∞)
    rw [← hprod_comb]
    unfold Z m_val I_kept
    ring
  -- Step 2: Sum over all `r : D → ℕ` and apply `ennreal_tsum_pi_prod` + `ennreal_tsum_pow_div_factorial`
  have htsum_prod :
      (∑' r : D → ℕ,
        ∏ e : D, (4 * (z e.val * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞)) =
      ∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * (z e * edgeMoment k τ s e).toReal)) := by
    rw [ennreal_tsum_pi_prod (fun (e : D) (m : ℕ) =>
      (4 * (z e.val * m_val e)) ^ m / (m.factorial : ℝ≥0∞))]
    refine Finset.prod_bij (fun (e : D) _ => e.val)
      (fun e _ => e.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ => ?_)
    have hne_top : 4 * (z e.val * m_val e) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (hz e.val e.2) (hm_ne_top e.val e.2))
    rw [ennreal_tsum_pow_div_factorial hne_top, ENNReal.toReal_mul]
    simp [m_val]
  have h1 : (∑' r : {r : D → ℕ // AllowedR r}, (∏ e : D, z e.val ^ r.val e) * fixedRepWeightedSum D AllowedE k s r.val) ≤
      ∑' r : {r : D → ℕ // AllowedR r}, term r.val := tsum_le_tsum hterm
  have h2 : (∑' r : {r : D → ℕ // AllowedR r}, term r.val) ≤ ∑' r : D → ℕ, term r :=
    tsum_comp_le_tsum_of_injective Subtype.val_injective term
  have h3 : (∑' r : D → ℕ, term r) =
      2 * (2 : ℝ≥0∞) ^ D.card *
        (∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * (z e * edgeMoment k τ s e).toReal))) *
        I_kept := by
    dsimp only [term]
    rw [ENNReal.tsum_mul_left, htsum_prod]
    ring
  exact (h1.trans h2).trans_eq h3


end
end CoulombR3.Section3




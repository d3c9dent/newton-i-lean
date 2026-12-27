import NewtonI.Outside.Labels
import NewtonI.Outside.BinaryCompare

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph Series
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Outside.Network
open NewtonI.Linear NewtonI.Linear.System NewtonI.Dress
open CoulombR3.Section3.Exterior
set_option maxRecDepth 4000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 2000000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k t : ℝ} {i v q : Fin A.n}
variable {P : Ranks} {H₀ : (Complete A.n).Subgraph} {d ξ c B α : ℝ} {M : ℕ} {deep : Bool}
variable {e : Sym2 (Fin A.n)}

lemma binary_next_mutual (hb : s(i,v) ∈ R.binarySet) :
    (R.scheme S P H₀ d M ξ deep).net.next i s(i,v) = ∅ := by
  ext j
  simp only [Network.next, Finset.mem_filter, Finset.notMem_empty, iff_false]
  intro h
  exact h.2.1 hb

lemma binary_next_left
    (P : Ranks) (H₀ : (Complete A.n).Subgraph) (d ξ : ℝ) (M : ℕ) (deep : Bool)
    (hv : i ≠ v) (hb : s(i,v) ∈ R.binarySet)
    (hq : i ≠ q) (hqv : v ≠ q) :
    (R.scheme S P H₀ d M ξ deep).net.next i s(i,q) = {q} := by
  ext j
  simp only [Network.next, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro h
    have hm := h.2
    obtain ⟨hnot, hm⟩ := hm
    rcases hm with hm | hm
    · exact (hm.1 ⟨v, hv, hb⟩).elim
    · obtain ⟨w, hw, hbw, x, hx, hxj, he⟩ := hm
      have hwv : w = v := partner_eq R hv hw hb hbw
      subst w
      have hj : j = i ∨ j = q := by
        simpa [Sym2.mem_iff] using h.1
      rcases hj with hji | hjq
      · subst j
        rcases hx with hx | hx
        · exact (hxj hx).elim
        · rw [hx] at he
          rcases Sym2.eq_iff.mp he with h' | h'
          · exact (hv h'.1).elim
          · exact (hqv h'.2.symm).elim
      · exact hjq
  · intro hj
    subst j
    refine ⟨by simp [Sym2.mem_iff], (binary_move R S P H₀ d ξ M deep hv hb hq hqv).1⟩

lemma binary_next_right
    (P : Ranks) (H₀ : (Complete A.n).Subgraph) (d ξ : ℝ) (M : ℕ) (deep : Bool)
    (hv : i ≠ v) (hb : s(i,v) ∈ R.binarySet)
    (hq : i ≠ q) (hqv : v ≠ q) :
    (R.scheme S P H₀ d M ξ deep).net.next i s(v,q) = {q} := by
  ext j
  simp only [Network.next, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro h
    have hm := h.2
    obtain ⟨hnot, hm⟩ := hm
    rcases hm with hm | hm
    · exact (hm.1 ⟨v, hv, hb⟩).elim
    · obtain ⟨w, hw, hbw, x, hx, hxj, he⟩ := hm
      have hwv : w = v := partner_eq R hv hw hb hbw
      subst w
      have hj : j = v ∨ j = q := by
        simpa [Sym2.mem_iff] using h.1
      rcases hj with hjv | hjq
      · subst j
        rcases hx with hx | hx
        · rw [hx] at he
          rcases Sym2.eq_iff.mp he with h' | h'
          · exact (hv h'.1.symm).elim
          · exact (hq h'.2.symm).elim
        · exact (hxj hx).elim
      · exact hjq
  · intro hj
    subst j
    refine ⟨by simp [Sym2.mem_iff], (binary_move R S P H₀ d ξ M deep hv hb hq hqv).2⟩

lemma binary_next_off
    (hv : i ≠ v) (hb : s(i,v) ∈ R.binarySet)
    (hi : i ∉ e) (hv' : v ∉ e) :
    (R.scheme S P H₀ d M ξ deep).net.next i e = ∅ := by
  ext j
  simp only [Network.next, Finset.mem_filter, Finset.notMem_empty, iff_false]
  intro h
  have hm := h.2
  obtain ⟨_, hm⟩ := hm
  rcases hm with hm | hm
  · exact (hm.1 ⟨v, hv, hb⟩).elim
  · obtain ⟨w, hw, hbw, x, hx, _, heq⟩ := hm
    have hwv : w = v := partner_eq R hv hw hb hbw
    have hxmem : x ∈ e := by
      rw [heq]
      exact Sym2.mem_mk_left _ _
    rcases hx with hx | hx
    · rw [hx] at hxmem
      exact hi hxmem
    · rw [hx, hwv] at hxmem
      exact hv' hxmem

lemma star_disj (hv : i ≠ v) {q q' : Fin A.n}
    (hq : q ≠ i) (hqv : q ≠ v) (hq' : q' ≠ v) :
    s(i,q) ≠ s(v,q') := by
  intro he
  rcases Sym2.eq_iff.mp he with h | h
  · exact hv h.1
  · exact hqv h.2

lemma binary_advance
    (P : Ranks) (H₀ : (Complete A.n).Subgraph) (d ξ : ℝ) (M : ℕ) (deep : Bool)
    (hl : (R.scheme S P H₀ d M ξ deep).linked i)
    (hv : i ≠ v) (hb : s(i,v) ∈ R.binarySet)
    (X : Signal (Fin A.n))
    (_mx : ∀ j, AEMeasurable (X j) (volume.restrict (Icc 0 t))) :
    (R.scheme S P H₀ d M ξ deep).net.advance (R.word S k) X i t =
      ENNReal.ofReal (R.N^(6*ξ)) *
        ∑ q : Fin A.n, if q = i ∨ q = v then 0 else
          (∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (R.word S k s(i,q) u * X q u)) +
            ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (R.word S k s(v,q) u * X q u) := by
  unfold Network.advance
  have hp : (R.scheme S P H₀ d M ξ deep).net.pay i = ENNReal.ofReal (R.N^(6*ξ)) := by
    change (if (R.scheme S P H₀ d M ξ deep).linked i then
        (R.scheme S P H₀ d M ξ deep).gain else 1) = _
    rw [ite_eq_left hl]
    rfl
  rw [hp]
  let f := fun e : Sym2 (Fin A.n) =>
    ∑ j ∈ (R.scheme S P H₀ d M ξ deep).net.next i e,
      oneStep (R.word S k) X e j t
  let IL := (Finset.univ.erase i).erase v
  have hmut : f s(i,v) = 0 := by
    simp [f, binary_next_mutual R S hb]
  have hleft : ∀ q ∈ IL, f s(i,q) =
      ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (R.word S k s(i,q) u * X q u) := by
    intro q hq
    have hqi : i ≠ q := (Finset.ne_of_mem_erase (Finset.mem_erase.mp hq).2).symm
    have hqv : v ≠ q := (Finset.ne_of_mem_erase hq).symm
    simp [f, binary_next_left R S P H₀ d ξ M deep hv hb hqi hqv, oneStep]
  have hright : ∀ q ∈ IL, f s(v,q) =
      ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (R.word S k s(v,q) u * X q u) := by
    intro q hq
    have hqi : i ≠ q := (Finset.ne_of_mem_erase (Finset.mem_erase.mp hq).2).symm
    have hqv : v ≠ q := (Finset.ne_of_mem_erase hq).symm
    simp [f, binary_next_right R S P H₀ d ξ M deep hv hb hqi hqv, oneStep]
  have hz : ∀ e, ((i ∉ e ∧ v ∉ e) ∨ e.IsDiag ∨ e = s(i,v)) → f e = 0 := by
    intro e he
    rcases he with he | he | he
    · simp [f, binary_next_off R S hv hb he.1 he.2]
    · simp [f, next_diag R S he]
    · simpa [he] using hmut
  have hkeep : ∑ e, f e =
      ∑ e ∈ (IL.image fun q => s(i,q)) ∪ (IL.image fun q => s(v,q)), f e := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro e he
      exact Finset.mem_univ _
    · intro e _ he
      have hnot : e ∉ IL.image (fun q => s(i,q)) ∧ e ∉ IL.image (fun q => s(v,q)) := by
        simpa [Finset.mem_union] using he
      by_cases hd : e.IsDiag
      · exact hz e (Or.inr (Or.inl hd))
      by_cases hmut' : e = s(i,v)
      · exact hz e (Or.inr (Or.inr hmut'))
      by_cases hi : i ∈ e
      · obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.mp hi
        have hqi : q ≠ i := fun h => hd (by rw [← h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hqv : q ≠ v := by
          intro hqv
          exact hmut' (by rw [hqv])
        exact (hnot.1 (Finset.mem_image.mpr ⟨q,
          Finset.mem_erase.mpr ⟨hqv, Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ _⟩⟩, rfl⟩)).elim
      by_cases hvmem : v ∈ e
      · obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.mp hvmem
        have hqv : q ≠ v := fun h => hd (by rw [← h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hqi : q ≠ i := by
          intro hqi
          exact hmut' (by rw [hqi, Sym2.eq_swap])
        exact (hnot.2 (Finset.mem_image.mpr ⟨q,
          Finset.mem_erase.mpr ⟨hqv, Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ _⟩⟩, rfl⟩)).elim
      · exact hz e (Or.inl ⟨hi, hvmem⟩)
  have hdisj : Disjoint (IL.image fun q => s(i,q)) (IL.image fun q => s(v,q)) := by
    refine Finset.disjoint_left.mpr ?_
    intro e heL heR
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp heL
    obtain ⟨q', hq', heq⟩ := Finset.mem_image.mp heR
    exact star_disj hv
      (Finset.ne_of_mem_erase (Finset.mem_erase.mp hq).2)
      (Finset.ne_of_mem_erase hq)
      (Finset.ne_of_mem_erase hq') heq.symm
  have hinjL : ∀ q₁ ∈ IL, ∀ q₂ ∈ IL, s(i,q₁) = s(i,q₂) → q₁ = q₂ := by
    intro q₁ h₁ q₂ h₂ heq
    exact star_inj (Finset.ne_of_mem_erase (Finset.mem_erase.mp h₁).2)
      (Finset.ne_of_mem_erase (Finset.mem_erase.mp h₂).2) heq
  have hinjR : ∀ q₁ ∈ IL, ∀ q₂ ∈ IL, s(v,q₁) = s(v,q₂) → q₁ = q₂ := by
    intro q₁ h₁ q₂ h₂ heq
    exact star_inj (i := v) (Finset.ne_of_mem_erase h₁) (Finset.ne_of_mem_erase h₂) heq
  rw [hkeep, Finset.sum_union hdisj, Finset.sum_image hinjL, Finset.sum_image hinjR]
  have hIL : ∑ q ∈ IL, (f s(i,q) + f s(v,q)) =
      ∑ q : Fin A.n, if q = i ∨ q = v then 0 else
        (∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (R.word S k s(i,q) u * X q u)) +
          ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (R.word S k s(v,q) u * X q u) := by
    have hsub : ∑ q : Fin A.n, (if q = i ∨ q = v then 0 else
          (∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (R.word S k s(i,q) u * X q u)) +
            ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (R.word S k s(v,q) u * X q u)) =
        ∑ q ∈ IL, ((∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (R.word S k s(i,q) u * X q u)) +
          ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (R.word S k s(v,q) u * X q u)) := by
      rw [← Finset.sum_subset (Finset.subset_univ IL)]
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hqi : q ≠ i := Finset.ne_of_mem_erase (Finset.mem_erase.mp hq).2
        have hqv : q ≠ v := Finset.ne_of_mem_erase hq
        simp [hqi, hqv]
      · intro q _ hq
        have : q = i ∨ q = v := by
          by_contra h
          exact hq (Finset.mem_erase.mpr
            ⟨fun hvq => h (Or.inr hvq),
              Finset.mem_erase.mpr ⟨fun hiq => h (Or.inl hiq), Finset.mem_univ _⟩⟩)
        simp [this]
    rw [hsub]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hleft q hq, hright q hq]
  rw [← Finset.sum_add_distrib, hIL]

lemma others_sum {a b : Fin A.n} (f : Fin A.n → ℝ≥0∞) :
    ∑ x : Outside a b, f x.val =
      ∑ q : Fin A.n, if q = a ∨ q = b then 0 else f q := by
  have hcoe : ∑ x : Outside a b, f x.val = ∑ q ∈ others a b, f q :=
    Finset.sum_coe_sort _ _
  have hsub : ∑ q : Fin A.n, (if q = a ∨ q = b then 0 else f q) =
      ∑ q ∈ others a b, f q := by
    rw [← Finset.sum_subset (Finset.subset_univ (others a b))]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have h1 : q ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      have h2 : q ≠ b := (Finset.mem_erase.mp hq).1
      simp [h1, h2]
    · intro q _ hq
      have : q = a ∨ q = b := by
        by_contra h
        exact hq (Finset.mem_erase.mpr
          ⟨fun hbq => h (Or.inr hbq),
            Finset.mem_erase.mpr ⟨fun haq => h (Or.inl haq), Finset.mem_univ _⟩⟩)
      simp [this]
  exact hcoe.trans hsub.symm

lemma binary_sub_net_labels
    (P : Ranks) (H₀ : (Complete A.n).Subgraph) (d ξ : ℝ) (M : ℕ) (deep : Bool)
    (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    (hn : Allowance R.N c ξ)
    (hp : A.b^diagPower A ≤ R.N^(ξ/8))
    (hx : R.ExteriorLabels S H₀.verts)
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hk : 1 ≤ k)
    (U : R.Exterior S H₀) (hi : i ∉ H₀.verts)
    (hl : (R.scheme S P H₀ d M ξ deep).linked i)
    (ht : t ∈ R.commonSet S) :
    ‖U.z i t‖ₑ ≤
      (R.scheme S P H₀ d M ξ deep).net.advance (R.word S k)
        (fun j u => ‖U.z j u‖ₑ) i t := by
  obtain ⟨v, hv, hb⟩ := R.binary_partner S hl
  have hvout : v ∉ H₀.verts := R.partner_out S hval hi hv hb
  let e := R.label s(i,v)
  have he : e = Edge.make hv := edge_pair R.thre hv
  have htiny : R.P.tiny e := hb
  have hends : (e.l = i ∧ e.r = v) ∨ (e.l = v ∧ e.r = i) := by
    rw [he]
    exact Edge.orientation hv
  have hcell' : R.SameCell S e := by
    have m := hx.on_pair hi hvout hv
    have h := hx.at_edge m.1 m.2
    exact ⟨htiny,h.2.1.mp htiny,h.2.2⟩
  have mx : ∀ j, AEMeasurable (fun u => ‖U.z j u‖ₑ) (volume.restrict (Icc 0 t)) :=
    fun j => ((Exterior.aemeas_z R S U j).mono_set (Icc_subset_Icc_right ht.2)).enorm
  have hpos : ‖U.z i t‖ₑ ≤ ‖R.pairPos S U e t‖ₑ := by
    rw [pairPos, ← ofReal_norm, ← ofReal_norm]
    rcases hends with h | h
    · have hz : U.z i t = outX (R.pairPos S U e t) := by
        simp [pairPos, h.1, left_join]
      rw [hz]
      exact ENNReal.ofReal_le_ofReal (outX_norm _)
    · have hz : U.z i t = outY (R.pairPos S U e t) := by
        simp [pairPos, h.2, right_join]
      rw [hz]
      exact ENNReal.ofReal_le_ofReal (outY_norm _)
  have hl' : e.l ∉ H₀.verts := by
    rcases hends with h | h
    · simpa [h.1] using hi
    · simpa [h.1] using hvout
  have hr' : e.r ∉ H₀.verts := by
    rcases hends with h | h
    · simpa [h.2] using hvout
    · simpa [h.2] using hi
  refine hpos.trans ((R.pair_bound S a b hcell' hn hp U hl' hr' ht).trans ?_)
  rw [R.binary_advance S P H₀ d ξ M deep hl hv hb _ mx]
  have hgain : 0 ≤ R.N^(6*ξ) := Real.rpow_nonneg R.nn.le _
  have hpt : ∀ u ∈ Icc (0:ℝ) t,
      ENNReal.ofReal (R.N^(6*ξ) * (t-u)) * ‖R.pairIn S U e u‖ₑ ≤
        ENNReal.ofReal (R.N^(6*ξ)) *
          ∑ q : Fin A.n, if q = i ∨ q = v then 0 else
            ENNReal.ofReal (t-u) *
              (R.word S k s(i,q) u * ‖U.z q u‖ₑ +
                R.word S k s(v,q) u * ‖U.z q u‖ₑ) := by
    intro u hu
    have hu' : u ∈ R.commonSet S := ⟨hu.1, hu.2.trans ht.2⟩
    have hbnd := R.pairIn_bound S hk U e hu'
    have hstars :
        (∑ x : Outside e.l e.r, R.word S k s(e.l,x.val) u * ‖U.z x.val u‖ₑ) +
          ∑ x : Outside e.r e.l, R.word S k s(e.r,x.val) u * ‖U.z x.val u‖ₑ =
        ∑ q : Fin A.n, if q = i ∨ q = v then 0 else
          R.word S k s(i,q) u * ‖U.z q u‖ₑ +
            R.word S k s(v,q) u * ‖U.z q u‖ₑ := by
      rw [others_sum (f := fun q => R.word S k s(e.l,q) u * ‖U.z q u‖ₑ),
        others_sum (a := e.r) (b := e.l)
          (f := fun q => R.word S k s(e.r,q) u * ‖U.z q u‖ₑ),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases hends with h | h
      · by_cases hq : q = i ∨ q = v
        · have : q = e.l ∨ q = e.r := by
            rcases hq with hq | hq
            · exact Or.inl (hq.trans h.1.symm)
            · exact Or.inr (hq.trans h.2.symm)
          have this' : q = e.r ∨ q = e.l := this.symm
          simp [hq, this, this']
        · have hq' : ¬ (q = e.l ∨ q = e.r) := by
            intro h'
            rcases h' with h' | h'
            · exact hq (Or.inl (h'.trans h.1))
            · exact hq (Or.inr (h'.trans h.2))
          have hq'' : ¬ (q = e.r ∨ q = e.l) := fun h' => hq' h'.symm
          have hqvi : ¬ (q = v ∨ q = i) := fun h' => hq h'.symm
          simp [hq, hq', hq'', hqvi, h.1, h.2]
      · by_cases hq : q = i ∨ q = v
        · have : q = e.l ∨ q = e.r := by
            rcases hq with hq | hq
            · exact Or.inr (hq.trans h.2.symm)
            · exact Or.inl (hq.trans h.1.symm)
          have this' : q = e.r ∨ q = e.l := this.symm
          simp [hq, this, this']
        · have hq' : ¬ (q = e.l ∨ q = e.r) := by
            intro h'
            rcases h' with h' | h'
            · exact hq (Or.inr (h'.trans h.1))
            · exact hq (Or.inl (h'.trans h.2))
          have hq'' : ¬ (q = e.r ∨ q = e.l) := fun h' => hq' h'.symm
          have hqvi : ¬ (q = v ∨ q = i) := fun h' => hq h'.symm
          simp [hq, hq', hq'', hqvi, h.1, h.2, add_comm]
    have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
    rw [ENNReal.ofReal_mul hgain, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (mul_le_mul_right hbnd _).trans ?_
    rw [hstars, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    split_ifs
    · simp
    · rw [mul_add]
  refine (setLIntegral_mono' measurableSet_Icc hpt).trans ?_
  have hmeas : ∀ q, AEMeasurable (fun u =>
      if q = i ∨ q = v then 0 else
        ENNReal.ofReal (t-u) *
          (R.word S k s(i,q) u * ‖U.z q u‖ₑ +
            R.word S k s(v,q) u * ‖U.z q u‖ₑ))
      (volume.restrict (Icc 0 t)) := by
    intro q
    by_cases hq : q = i ∨ q = v
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      refine ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).aemeasurable.mul
        (((R.word_meas S k _).aemeasurable.mul (mx q)).add
          ((R.word_meas S k _).aemeasurable.mul (mx q))))
  have hpull :
      (∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (R.N^(6*ξ)) *
          ∑ q : Fin A.n, if q = i ∨ q = v then 0 else
            ENNReal.ofReal (t-u) *
              (R.word S k s(i,q) u * ‖U.z q u‖ₑ +
                R.word S k s(v,q) u * ‖U.z q u‖ₑ)) =
        ENNReal.ofReal (R.N^(6*ξ)) *
          ∫⁻ u in Icc (0:ℝ) t,
            ∑ q : Fin A.n, if q = i ∨ q = v then 0 else
              ENNReal.ofReal (t-u) *
                (R.word S k s(i,q) u * ‖U.z q u‖ₑ +
                  R.word S k s(v,q) u * ‖U.z q u‖ₑ) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hpull]
  refine mul_le_mul_right ?_ _
  rw [lintegral_finsetSum' _ fun q _ => hmeas q]
  refine Finset.sum_le_sum fun q _ => ?_
  split_ifs
  · simp
  · have hsplit :
        (∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) *
            (R.word S k s(i,q) u * ‖U.z q u‖ₑ +
              R.word S k s(v,q) u * ‖U.z q u‖ₑ)) =
          (∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) *
              (R.word S k s(i,q) u * ‖U.z q u‖ₑ)) +
            ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) *
              (R.word S k s(v,q) u * ‖U.z q u‖ₑ) := by
      rw [← lintegral_add_left']
      · refine lintegral_congr fun u => ?_
        ring
      · exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).aemeasurable.mul
          ((R.word_meas S k _).aemeasurable.mul (mx q)))
    exact hsplit.le

lemma exterior_sub_net_labels
    (P : Ranks) (H₀ : (Complete A.n).Subgraph) (d ξ : ℝ) (M : ℕ) (deep : Bool)
    (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    (hn : Allowance R.N c ξ)
    (hp : A.b^diagPower A ≤ R.N^(ξ/8))
    (hx : R.ExteriorLabels S H₀.verts)
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hk : 1 ≤ k)
    (U : R.Exterior S H₀) (hi : i ∉ H₀.verts)
    (ht : t ∈ R.commonSet S) :
    ‖U.z i t‖ₑ ≤
      (R.scheme S P H₀ d M ξ deep).net.advance (R.word S k)
        (fun j u => ‖U.z j u‖ₑ) i t := by
  by_cases hl : (R.scheme S P H₀ d M ξ deep).linked i
  · exact R.binary_sub_net_labels S P H₀ d ξ M deep a b hn hp hx hval hk U hi hl ht
  · exact R.singleton_sub_net S hk U hi hl ht

/- Specializations to identical exterior phases. -/
lemma binary_sub_net
    (P : Ranks) (H₀ : (Complete A.n).Subgraph) (d ξ : ℝ) (M : ℕ) (deep : Bool)
    (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    (hn : Allowance R.N c ξ)
    (hp : A.b^diagPower A ≤ R.N^(ξ/8))
    (hx : ∀ i, i ∉ H₀.verts → R.P.x i = S.P.x i)
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hk : 1 ≤ k)
    (U : R.Exterior S H₀) (hi : i ∉ H₀.verts)
    (hl : (R.scheme S P H₀ d M ξ deep).linked i)
    (ht : t ∈ R.commonSet S) :
    ‖U.z i t‖ₑ ≤
      (R.scheme S P H₀ d M ξ deep).net.advance (R.word S k)
        (fun j u => ‖U.z j u‖ₑ) i t :=
  binary_sub_net_labels R S P H₀ d ξ M deep a b hn hp (Trial.ext_init R S H₀.verts hx) hval hk U hi hl ht

lemma exterior_sub_net
    (P : Ranks) (H₀ : (Complete A.n).Subgraph) (d ξ : ℝ) (M : ℕ) (deep : Bool)
    (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    (hn : Allowance R.N c ξ)
    (hp : A.b^diagPower A ≤ R.N^(ξ/8))
    (hx : ∀ i, i ∉ H₀.verts → R.P.x i = S.P.x i)
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hk : 1 ≤ k)
    (U : R.Exterior S H₀) (hi : i ∉ H₀.verts)
    (ht : t ∈ R.commonSet S) :
    ‖U.z i t‖ₑ ≤
      (R.scheme S P H₀ d M ξ deep).net.advance (R.word S k)
        (fun j u => ‖U.z j u‖ₑ) i t :=
  exterior_sub_net_labels R S P H₀ d ξ M deep a b hn hp (Trial.ext_init R S H₀.verts hx) hval hk U hi ht

end
end NewtonI.Physical.Trial

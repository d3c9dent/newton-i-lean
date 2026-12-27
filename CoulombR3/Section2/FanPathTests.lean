import CoulombR3.Section2.FanEdgeTests

/-! Identify the fixed-scale product law for the large-test path class with
the iterated path expectation used in the two-time estimate. -/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal

namespace CoulombR3.Section2
open CoulombR3.Section1

private theorem fan_pi_last_lintegral {k : ℕ} (μ : Measure PhasePoint)
    [IsProbabilityMeasure μ] {f : (Fin (k + 1) → PhasePoint) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂(Measure.pi (fun _ : Fin (k + 1) => μ)) =
      ∫⁻ w, ∫⁻ z, f (Fin.insertNth (Fin.last k) w z)
        ∂(Measure.pi (fun _ : Fin k => μ)) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => PhasePoint) (Fin.last k)
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (Fin.last k)
  have hg : Measurable (fun p => f (e.symm p)) := hf.comp e.symm.measurable
  have hmap := lintegral_map (μ := Measure.pi (fun _ : Fin (k + 1) => μ)) hg he.measurable
  rw [he.map_eq] at hmap
  rw [lintegral_prod _ hg.aemeasurable] at hmap
  simpa [e] using hmap.symm

/-- Products with a new last test. The last internal label is exposed as a
coordinate rather than absorbed into an endpoint. -/
private noncomputable def fanWProduct (B : ExtendedBackground) (J : Set ℝ) (C : ℝ)
    (X V Y U : ℝ → R3) :
    ∀ k : ℕ, (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin k → PhasePoint) → ℝ≥0∞
  | 0, p, q, _ => WTest J C (p 0) (q 0) X V Y U
  | k + 1, p, q, z =>
      let Z := fun t => (B.Ψ 0 t (z (Fin.last k))).1
      let W := fun t => (B.Ψ 0 t (z (Fin.last k))).2
      fanWProduct B J C X V Z W k (fun i => p i.castSucc) (fun i => q i.castSucc)
        (fun i => z i.castSucc) *
      WTest J C (p (Fin.last (k + 1))) (q (Fin.last (k + 1))) Z W Y U

private theorem fanWProduct_measurable (B : ExtendedBackground) (J : Set ℝ) (C : ℝ)
    {α : Type*} [MeasurableSpace α]
    {X V Y U : α → ℝ → R3}
    (hX : Measurable (fun a : α × ℝ => X a.1 a.2))
    (hV : Measurable (fun a : α × ℝ => V a.1 a.2))
    (hY : Measurable (fun a : α × ℝ => Y a.1 a.2))
    (hU : Measurable (fun a : α × ℝ => U a.1 a.2)) :
    ∀ (k : ℕ) (p q : Fin (k + 1) → ℝ) (z : α → Fin k → PhasePoint),
      Measurable z → Measurable (fun a => fanWProduct B J C (X a) (V a) (Y a) (U a) k p q (z a)) := by
  intro k
  induction k generalizing Y U with
  | zero =>
    intro p q z _
    exact fan_WTest_measurable J C (p 0) (q 0) hX hV hY hU
  | succ k ih =>
    intro p q z hz
    let Z (a : α) (t : ℝ) := (B.Ψ 0 t (z a (Fin.last k))).1
    let W (a : α) (t : ℝ) := (B.Ψ 0 t (z a (Fin.last k))).2
    have hm : Measurable (fun a : α × ℝ => B.Ψ 0 a.2 (z a.1 (Fin.last k))) :=
      B.hΨ0_joint_meas.comp (measurable_snd.prodMk
        (((measurable_pi_apply (Fin.last k)).comp hz).comp measurable_fst))
    have hZ : Measurable (fun a : α × ℝ => Z a.1 a.2) := measurable_fst.comp hm
    have hW : Measurable (fun a : α × ℝ => W a.1 a.2) := measurable_snd.comp hm
    have hz' : Measurable (fun a (i : Fin k) => z a i.castSucc) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp hz
    exact (ih hZ hW _ _ _ hz').mul
      (fan_WTest_measurable J C _ _ hZ hW hY hU)

private theorem fanWProduct_lintegral (B : ExtendedBackground) (J : Set ℝ) (C : ℝ)
    {X V Y U : ℝ → R3} (hX : Measurable X) (hV : Measurable V)
    (hY : Measurable Y) (hU : Measurable U) (k : ℕ) (p q : Fin (k + 1) → ℝ) :
    ∫⁻ z, fanWProduct B J C X V Y U k p q z
        ∂(Measure.pi (fun _ : Fin k => phaseDensity (B.f 0))) =
      B.pathExpectation J C X V Y U k p q := by
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  induction k generalizing Y U with
  | zero =>
    simp only [fanWProduct, ExtendedBackground.pathExpectation, lintegral_const,
      measure_univ, mul_one]
  | succ k ih =>
    have hm := fanWProduct_measurable B J C (α := Fin (k + 1) → PhasePoint)
      (X := fun _ => X) (V := fun _ => V) (Y := fun _ => Y) (U := fun _ => U)
      (hX.comp measurable_snd) (hV.comp measurable_snd)
      (hY.comp measurable_snd) (hU.comp measurable_snd) (k + 1) p q id measurable_id
    change Measurable (fun a => fanWProduct B J C X V Y U (k + 1) p q a) at hm
    change (∫⁻ z, fanWProduct B J C X V Y U (k + 1) p q z
      ∂(Measure.pi (fun _ : Fin (k + 1) => μ))) = _
    rw [fan_pi_last_lintegral μ hm, ExtendedBackground.pathExpectation]
    congr 1
    funext w
    let Z := fun t => (B.Ψ 0 t w).1
    let W := fun t => (B.Ψ 0 t w).2
    have hflow : Measurable (fun t => B.Ψ 0 t w) :=
      B.hΨ0_joint_meas.comp (measurable_id.prodMk measurable_const)
    have hZm : Measurable Z := measurable_fst.comp hflow
    have hWm : Measurable W := measurable_snd.comp hflow
    have hinner := fanWProduct_measurable B J C (α := Fin k → PhasePoint)
      (X := fun _ => X) (V := fun _ => V) (Y := fun _ => Z) (U := fun _ => W)
      (hX.comp measurable_snd) (hV.comp measurable_snd)
      (hZm.comp measurable_snd) (hWm.comp measurable_snd) k
      (fun i => p i.castSucc) (fun i => q i.castSucc) id measurable_id
    have hprefix (z : Fin k → PhasePoint) :
        (fun i : Fin k => Fin.insertNth (α := fun _ => PhasePoint) (Fin.last k) w z i.castSucc) = z := by
      funext i
      have hi := Fin.insertNth_apply_succAbove (α := fun _ => PhasePoint) (Fin.last k) w z i
      simpa only [Fin.succAbove_last] using hi
    simp only [fanWProduct, Fin.insertNth_apply_same, hprefix]
    change Measurable (fun z => fanWProduct B J C X V Z W k
      (fun i => p i.castSucc) (fun i => q i.castSucc) z) at hinner
    rw [lintegral_mul_const _ hinner]
    exact congrArg (· * _) (ih hZm hWm _ _)


/-- The fixed-scale event that every edge of the path has a large test.
The internal coordinate order is the same as for `fanWProduct`. -/
def FanLargePath (B : ExtendedBackground) (J : Set ℝ) (C : ℝ) (b : ℝ)
    (X V Y U : ℝ → R3) :
    ∀ k : ℕ, (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin k → PhasePoint) → Prop
  | 0, p, q, _ => ENNReal.ofReal ((b ^ 2)⁻¹) ≤ WTest J C (p 0) (q 0) X V Y U
  | k + 1, p, q, z =>
      let Z := fun t => (B.Ψ 0 t (z (Fin.last k))).1
      let W := fun t => (B.Ψ 0 t (z (Fin.last k))).2
      FanLargePath B J C b X V Z W k (fun i => p i.castSucc) (fun i => q i.castSucc)
        (fun i => z i.castSucc) ∧
      ENNReal.ofReal ((b ^ 2)⁻¹) ≤
        WTest J C (p (Fin.last (k + 1))) (q (Fin.last (k + 1))) Z W Y U

private theorem fanLargePath_one_le (B : ExtendedBackground) (J : Set ℝ) (C : ℝ)
    {b : ℝ} (hb : 0 < b) {X V Y U : ℝ → R3}
    (k : ℕ) (p q : Fin (k + 1) → ℝ) (z : Fin k → PhasePoint)
    (h : FanLargePath B J C b X V Y U k p q z) :
    1 ≤ ENNReal.ofReal (b ^ (2 * (k + 1))) * fanWProduct B J C X V Y U k p q z := by
  have htest {w : ℝ≥0∞} (hw : ENNReal.ofReal ((b ^ 2)⁻¹) ≤ w) :
      1 ≤ ENNReal.ofReal (b ^ 2) * w := by
    have hh := mul_le_mul_of_nonneg_left hw (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (b ^ 2) from bot_le)
    simpa only [← ENNReal.ofReal_mul (sq_nonneg b), mul_inv_cancel₀ (pow_ne_zero _ hb.ne'),
      ENNReal.ofReal_one] using hh
  induction k generalizing Y U with
  | zero => simpa [fanWProduct] using htest h
  | succ k ih =>
    obtain ⟨hp, hw⟩ := h
    have hh := mul_le_mul' (ih _ _ _ hp) (htest hw)
    rw [one_mul] at hh
    simpa only [fanWProduct, show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega,
      pow_add, ENNReal.ofReal_mul (pow_nonneg hb.le _), mul_mul_mul_comm] using hh

/-- For fixed edge scales, the Borel path estimate reduces to the iterated
large-test moment. A bound on the integral controls the outer measure even
before measurability of the path event is used. -/
theorem fan_large_path_probability (B : ExtendedBackground) (J : Set ℝ) (C : ℝ)
    {b : ℝ} (hb : 0 < b) {X V Y U : ℝ → R3}
    (hX : Measurable X) (hV : Measurable V) (hY : Measurable Y) (hU : Measurable U)
    (k : ℕ) (p q : Fin (k + 1) → ℝ) :
    (Measure.pi (fun _ : Fin k => phaseDensity (B.f 0)))
        {z | FanLargePath B J C b X V Y U k p q z} ≤
      ENNReal.ofReal (b ^ (2 * (k + 1))) * B.pathExpectation J C X V Y U k p q := by
  let P := Measure.pi (fun _ : Fin k => phaseDensity (B.f 0))
  let A := {z | FanLargePath B J C b X V Y U k p q z}
  let g := fun z => fanWProduct B J C X V Y U k p q z
  let c := ENNReal.ofReal (b ^ (2 * (k + 1)))
  have hg : Measurable g := fanWProduct_measurable B J C (α := Fin k → PhasePoint)
    (X := fun _ => X) (V := fun _ => V) (Y := fun _ => Y) (U := fun _ => U)
    (hX.comp measurable_snd)
    (hV.comp measurable_snd) (hY.comp measurable_snd) (hU.comp measurable_snd) k p q id measurable_id
  have hsub : A ⊆ {z | 1 ≤ c * g z} :=
    fun z hz => fanLargePath_one_le B J C hb k p q z hz
  have hc : Measurable (fun z => c * g z) := measurable_const.mul hg
  have hm := mul_meas_ge_le_lintegral₀ (μ := P) hc.aemeasurable 1
  rw [one_mul, lintegral_const_mul _ hg] at hm
  change P A ≤ c * B.pathExpectation J C X V Y U k p q
  refine (measure_mono hsub).trans (hm.trans_eq ?_)
  exact congrArg (c * ·) (fanWProduct_lintegral B J C hX hV hY hU k p q)


/-- Sum the all-large class over one independent scale choice for every edge.
The uniform bound on the iterated moment can come from the two-endpoint
interaction estimate or the estimate for at least three edges. -/
theorem fan_large_path_scale_union (B : ExtendedBackground) (J : Set ℝ) (C : ℝ)
    {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K) {X V Y U : ℝ → R3}
    (hX : Measurable X) (hV : Measurable V) (hY : Measurable Y) (hU : Measurable U)
    {ι : Type*} [Fintype ι] (k : ℕ) (p q : ι → ℝ)
    (hpath : ∀ a : Fin (k + 1) → ι,
      B.pathExpectation J C X V Y U k (p ∘ a) (q ∘ a) ≤ ENNReal.ofReal K) :
    (Measure.pi (fun _ : Fin k => phaseDensity (B.f 0))).real
      (⋃ a : Fin (k + 1) → ι, {z | FanLargePath B J C b X V Y U k (p ∘ a) (q ∘ a) z}) ≤
      (Fintype.card ι : ℝ) ^ (k + 1) * (b ^ (2 * (k + 1)) * K) := by
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  let P := Measure.pi (fun _ : Fin k => μ)
  let A (a : Fin (k + 1) → ι) := {z | FanLargePath B J C b X V Y U k (p ∘ a) (q ∘ a) z}
  have hn (a) : P.real (A a) ≤ b ^ (2 * (k + 1)) * K := by
    have ha := fan_large_path_probability B J C hb hX hV hY hU k (p ∘ a) (q ∘ a)
    have hbound := ha.trans (mul_le_mul_of_nonneg_left (hpath a)
      (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (b ^ (2 * (k + 1))) from bot_le))
    rw [← ENNReal.ofReal_mul (pow_nonneg hb.le _)] at hbound
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hb.le _) hK))
  change P.real (⋃ a, A a) ≤ _
  calc
    _ ≤ ∑ a, P.real (A a) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _a : Fin (k + 1) → ι, b ^ (2 * (k + 1)) * K := Finset.sum_le_sum fun a _ => hn a
    _ = _ := by simp [nsmul_eq_mul]


/-- Edge tests along a chain with a given first vertex. Each edge may use
its own test, so a designated short hit can carry the smaller slice bound. -/
def fanRootedChain (root : PhasePoint) :
    ∀ n : ℕ, (Fin n → Set (PhasePoint × PhasePoint)) → Set (Fin n → PhasePoint)
  | 0, _ => univ
  | n + 1, E => {z |
      (fun i : Fin n => z i.castSucc) ∈ fanRootedChain root n (fun i => E i.castSucc) ∧
      (Fin.lastCases (motive := fun _ => PhasePoint) root (fun i => z i.castSucc)
        (if h : n = 0 then Fin.last n else ⟨n - 1, by omega⟩), z (Fin.last n)) ∈ E (Fin.last n)}

/-- Successive conditioning from the free end of a rooted chain. -/
theorem fan_rooted_chain_probability (μ : Measure PhasePoint) [IsProbabilityMeasure μ]
    (root : PhasePoint) (n : ℕ) (E : Fin n → Set (PhasePoint × PhasePoint)) (c : Fin n → ℝ)
    (hE : ∀ i, MeasurableSet (E i)) (hc : ∀ i, 0 ≤ c i)
    (hslice : ∀ i x, μ.real {y | (x, y) ∈ E i} ≤ c i) :
    MeasurableSet (fanRootedChain root n E) ∧
      (Measure.pi (fun _ : Fin n => μ)).real (fanRootedChain root n E) ≤ ∏ i, c i := by
  induction n with
  | zero => simp [fanRootedChain, Measure.real]
  | succ n ih =>
    obtain ⟨hm, hb⟩ := ih (fun i => E i.castSucc) (fun i => c i.castSucc)
      (fun i => hE i.castSucc) (fun i => hc i.castSucc) (fun i => hslice i.castSucc)
    let e (z : Fin (n + 1) → PhasePoint) := fun i : Fin n => z i.castSucc
    let i₀ : Fin (n + 1) := if h : n = 0 then Fin.last n else ⟨n - 1, by omega⟩
    let anchor (z : Fin n → PhasePoint) := Fin.lastCases (motive := fun _ => PhasePoint) root z i₀
    have he : Measurable e := Measurable.of_eval fun i => measurable_pi_apply i.castSucc
    have ha : Measurable anchor := by
      unfold anchor
      refine Fin.lastCases (motive := fun i =>
        Measurable (fun z : Fin n → PhasePoint => Fin.lastCases (motive := fun _ => PhasePoint) root z i)) ?_ (fun i => ?_) i₀
      · simpa only [Fin.lastCases_last] using
          (measurable_const : Measurable (fun _ : Fin n → PhasePoint => root))
      · simpa only [Fin.lastCases_castSucc] using measurable_pi_apply (X := fun _ => PhasePoint) i
    have ht : Measurable (fun z : Fin (n + 1) → PhasePoint => (anchor (e z), z (Fin.last n))) :=
      (ha.comp he).prodMk (measurable_pi_apply _)
    let prev := fanRootedChain root n (fun i => E i.castSucc)
    let event := fanRootedChain root (n + 1) E
    have hmeas : MeasurableSet event := (he hm).inter (ht (hE (Fin.last n)))
    refine ⟨hmeas, ?_⟩
    have hprefix (z : Fin n → PhasePoint) (w : PhasePoint) :
        e (Fin.insertNth (α := fun _ => PhasePoint) (Fin.last n) w z) = z := by
      funext i
      simpa only [e, Fin.succAbove_last] using
        Fin.insertNth_apply_succAbove (α := fun _ => PhasePoint) (Fin.last n) w z i
    have hmem (z : Fin n → PhasePoint) (w : PhasePoint) :
        Fin.insertNth (α := fun _ => PhasePoint) (Fin.last n) w z ∈ event ↔ z ∈ prev ∧ (anchor z, w) ∈ E (Fin.last n) := by
      change e (Fin.insertNth (α := fun _ => PhasePoint) (Fin.last n) w z) ∈ prev ∧
        (anchor (e (Fin.insertNth (α := fun _ => PhasePoint) (Fin.last n) w z)),
          Fin.insertNth (α := fun _ => PhasePoint) (Fin.last n) w z (Fin.last n)) ∈ E (Fin.last n) ↔ _
      rw [hprefix, Fin.insertNth_apply_same]
    have hslice' (z : Fin n → PhasePoint) :
        μ.real {w | Fin.insertNth (α := fun _ => PhasePoint) (Fin.last n) w z ∈ event} ≤ c (Fin.last n) := by
      refine (measureReal_mono (h₂ := measure_ne_top _ _)
        (fun w hw => ((hmem z w).mp hw).2)).trans (hslice _ _)
    rw [Fin.prod_univ_castSucc, mul_comm]
    exact fan_last_coordinate μ hmeas prev hm (hc _) hslice'
      (fun z w hw => ((hmem z w).mp hw).1) hb


namespace FanWalk

/-- The distinct internal labels in the order of the physical path. -/
noncomputable def orderedLabels {N : ℕ} (W : FanWalk N) :
    Fin (W.nEdge - 1) ≃ W.sampleLabels := by
  classical
  let v (i : Fin (W.nEdge - 1)) : Fin (W.nEdge + 1) := ⟨i.1 + 1, by have := i.2; omega⟩
  have hv (i : Fin (W.nEdge - 1)) : W.IsInternal (v i) := by
    have := i.2
    simp only [v, IsInternal]
    omega
  let label (i : Fin (W.nEdge - 1)) : W.sampleLabels :=
    ⟨W.vert (v i), Finset.mem_image.mpr ⟨v i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv i⟩, rfl⟩⟩
  refine Equiv.ofBijective label ⟨?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hne' : v i ≠ v j := fun h => hne (Fin.ext (by
      have heq := congrArg Fin.val h
      simp only [v] at heq
      omega))
    exact W.hinternal _ _ (hv i).1 (hv i).2 (hv j).1 (hv j).2 hne' (congrArg Subtype.val hij)
  · intro l
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp l.2
    have hi' := (Finset.mem_filter.mp hi).2
    change 0 < i.1 ∧ i.1 < W.nEdge at hi'
    let j : Fin (W.nEdge - 1) := ⟨i.1 - 1, by omega⟩
    have hj : v j = i := Fin.ext (by simp only [v, j]; omega)
    exact ⟨j, Subtype.ext (by change W.vert (v j) = l.1; rw [hj]; exact he)⟩

/-- Reindex the actual physical-path hit event by ordered internal points. -/
noncomputable def orderedHitTest {N : ℕ} (W : FanWalk N) (B : VlasovBackground)
    (s b : ℝ) (left right : ℝ → PhasePoint) : Set (Fin (W.nEdge - 1) → PhasePoint) :=
  (fun z l => z (W.orderedLabels.symm l)) ⁻¹' W.hitTest B s b left right

/-- The law of the internal phase points of an actual walk is the product law
used by the path estimates. -/
theorem ordered_sample_law {N : ℕ} (W : FanWalk N) {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} (S : CharacteristicSample B N Ω) :
    Measure.map (fun ω i => S.Z (W.orderedLabels i).1 ω) S.P =
      Measure.pi (fun _ : Fin (W.nEdge - 1) => phaseDensity (B.f 0)) := by
  have h := S.hZ_iIndep.precomp
    (g := fun i => (W.orderedLabels i).1) (Subtype.val_injective.comp W.orderedLabels.injective)
  exact (h.map_fun_eq_pi_map (fun i => (S.hZ_meas (W.orderedLabels i).1).aemeasurable)).trans
    (congrArg Measure.pi (funext fun i => S.hZ_law (W.orderedLabels i).1))

/-- Exact equality between the probability used in `hpath` and the hit
event on a product of the initial phase laws. -/
theorem hitTest_prob_eq_ordered {N : ℕ} (W : FanWalk N) {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} (S : CharacteristicSample B N Ω)
    {s b : ℝ} (hs₀ : 0 ≤ s) (hsT : s ≤ B.T)
    {left right : ℝ → PhasePoint} (hl : ContinuousOn left (Icc 0 s))
    (hr : ContinuousOn right (Icc 0 s)) :
    S.P.real ((fun ω (l : W.sampleLabels) => S.Z l.1 ω) ⁻¹' W.hitTest B s b left right) =
      (Measure.pi (fun _ : Fin (W.nEdge - 1) => phaseDensity (B.f 0))).real
        (W.orderedHitTest B s b left right) := by
  let f (ω : Ω) (i : Fin (W.nEdge - 1)) := S.Z (W.orderedLabels i).1 ω
  have hf : Measurable f := Measurable.of_eval fun i => S.hZ_meas (W.orderedLabels i).1
  have hpre : Measurable (fun (z : Fin (W.nEdge - 1) → PhasePoint) (l : W.sampleLabels) =>
    z (W.orderedLabels.symm l)) := Measurable.of_eval fun l =>
      measurable_pi_apply (W.orderedLabels.symm l)
  have hordered : MeasurableSet (W.orderedHitTest B s b left right) :=
    (W.measurableSet_hitTest B hs₀ hsT hl hr).preimage hpre
  have heq : (fun ω (l : W.sampleLabels) => S.Z l.1 ω) ⁻¹' W.hitTest B s b left right =
      f ⁻¹' W.orderedHitTest B s b left right := by
    ext ω
    change (fun l : W.sampleLabels => S.Z l.1 ω) ∈ W.hitTest B s b left right ↔
      (fun l : W.sampleLabels => f ω (W.orderedLabels.symm l)) ∈ W.hitTest B s b left right
    simp only [f, Equiv.apply_symm_apply]
  rw [heq, Measure.real, Measure.real, ← W.ordered_sample_law S, Measure.map_apply hf hordered]

end FanWalk

/-- The analytic input is a per-word estimate on the ordered product space.
This is the exact input required to obtain the sum `hpath` by the existing
candidate count. Invalid words contribute zero. -/
theorem fan_ordered_expectation_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ (N : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {B : VlasovBackground}
      (S : CharacteristicSample B N Ω) {s : ℝ} (_hs₀ : 0 ≤ s) (_hsT : s ≤ B.T)
      {left right : ℝ → PhasePoint} (_hl : ContinuousOn left (Icc 0 s))
      (_hr : ContinuousOn right (Icc 0 s)) (valid : FanCandidate N → Prop),
      (∀ a, valid a →
        (Measure.pi (fun _ : Fin (a.walk.nEdge - 1) => phaseDensity (B.f 0))).real
          (a.walk.orderedHitTest B s (fanScale N) left right) ≤
          C * fanScale N ^ (2 * (a.walk.nEdge - 1)) *
            ((N : ℝ) ^ (-(1 / 50 : ℝ)) + fanScale N * (N : ℝ) ^ (6 / 50 : ℝ))) →
      (∑ a : FanCandidate N, S.P.real
        ((fun ω (l : a.walk.sampleLabels) => S.Z l.1 ω) ⁻¹'
          (if valid a then a.walk.hitTest B s (fanScale N) left right else ∅))) ≤
        (N : ℝ) ^ (-(1 / 80 : ℝ)) := by
  obtain ⟨N₀, hN₀, hsum⟩ := fan_candidate_expectation_bound C hC
  refine ⟨N₀, hN₀, fun N hN Ω _ B S s hs₀ hsT left right hl hr valid hp => ?_⟩
  refine hsum N hN _ fun a => ?_
  by_cases ha : valid a
  · rw [ite_eq_left ha, a.walk.hitTest_prob_eq_ordered S hs₀ hsT hl hr]
    exact hp a ha
  · rw [ite_eq_right ha, preimage_empty, measureReal_empty]
    have hb : 0 ≤ fanScale N := by unfold fanScale; positivity
    have hNpos : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    positivity

end CoulombR3.Section2

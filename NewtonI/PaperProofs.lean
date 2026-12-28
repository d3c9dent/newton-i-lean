import NewtonI.PaperStatement
import NewtonI.SpecificationProof

/-!
# Proofs for fixed labels

We restrict both limits to the particle counts that allow the specified
labels and prove the converse by cofinality. The total variation proposition
is also proved directly from the labelled error rate, retaining its exponent.
-/
open MeasureTheory Filter Set
open scoped Classical ENNReal ContDiff Topology BoundedContinuousFunction

namespace NewtonI.Specification.Paper
open NewtonI.Specification
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3500

lemma counts (k : ℕ) : Tendsto (fun n : Ici k => n.val) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (⟨max k m, le_max_left k m⟩ : Ici k)] with n hn
  exact (le_max_right k m).trans (show max k m ≤ n.val from hn)

lemma recover {T : ℝ} {g : Phase → ℝ} {χ : Phase → Path T} {k : ℕ}
    (hk : 1 ≤ k) (h : trajectories g χ k) : FixedLabels g χ k := by
  obtain ⟨prod,err,weak,one⟩ := h
  have fit (n : Ici k) : 0 < n.val ∧ k ≤ n.val := ⟨hk.trans n.property, n.property⟩
  refine ⟨⟨prod,?_,?_⟩,fun n hn => one n ((le_max_left 2 k).trans hn) _⟩
  · intro r hr
    refine ((err r hr).comp (counts k)).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, probabilityOfError, dite_eq_left (fit n)]
  · intro φ
    refine ((weak φ).comp (counts k)).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, dite_eq_left (fit n)]

/-- A limit along counts at least k implies the limit of any extension. -/
lemma from_counts {u : ℕ → ℝ} {l : ℝ} (k : ℕ)
    (h : Tendsto (fun n : Ici k => u n.val) atTop (𝓝 l)) :
    Tendsto u atTop (𝓝 l) := by
  intro s hs
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h.eventually hs)
  exact eventually_atTop.2 ⟨m.val,fun n hn => hm ⟨n,le_trans m.property hn⟩ hn⟩

lemma fixedLabels_iff {T : ℝ} {g : Phase → ℝ} {χ : Phase → Path T} {k : ℕ}
    (hk : 1 ≤ k) : FixedLabels g χ k ↔ trajectories g χ k := by
  refine ⟨?_,recover hk⟩
  rintro ⟨⟨prod,err,weak⟩,one⟩
  have fit (n : Ici k) : 0 < n.val ∧ k ≤ n.val := ⟨hk.trans n.property, n.property⟩
  refine ⟨prod,?_,?_,fun n hn hkn => one n (max_le hn hkn)⟩
  · intro r hr
    apply from_counts k
    refine (err r hr).congr' (Eventually.of_forall fun n => ?_)
    simp only [probabilityOfError, dite_eq_left (fit n)]
  · intro φ
    apply from_counts k
    refine (weak φ).congr' (Eventually.of_forall fun n => ?_)
    simp only [dite_eq_left (fit n)]

lemma all_labels_iff {T : ℝ} (g : Phase → ℝ) (χ : Phase → Path T) :
    (∀ k : ℕ, 1 ≤ k → FixedLabels g χ k) ↔ (∀ k : ℕ, 1 ≤ k → trajectories g χ k) :=
  ⟨fun h k hk => (fixedLabels_iff hk).mp (h k hk),
   fun h k hk => recover hk (h k hk)⟩

lemma maxPeak_eq (n : ℕ) (T z : ℝ) : maxPeak n T z = peakEvent n T z := by
  ext x
  simp only [maxPeak,peakEvent,mem_ofPred_eq,lt_max_iff]

/-- The event, the thresholds and the witnesses are preserved in both directions. -/
theorem statement_iff : NewtonI.Specification.Paper.TheoremA ↔ NewtonI.Specification.TheoremA := by
  simp only [NewtonI.Specification.Paper.TheoremA,NewtonI.Specification.TheoremA,maxPeak_eq,all_labels_iff]

/-- Theorem A with the fixed-label quantifiers and maximum in the tail event. -/
theorem theorem_A : NewtonI.Specification.Paper.TheoremA :=
  statement_iff.mpr verified

/-- The path part alone, independent of the tolerance used in the rate estimates. -/
theorem fixed_label_statement (g : Phase → ℝ) (hc : HasCompactSupport g)
    (hs : ContDiff ℝ ∞ g) (hn : ∀ᵐ z ∂volume, 0 ≤ g z) (hm : (∫ z, g z) = 1) :
    0 < window g ∧ ∃ f : ℝ → Phase → ℝ, ∀ T : ℝ, 0 < T → T ≤ window g →
      ∃ Φ χ, Vlasov g T f Φ χ ∧ FiniteObservables g T f ∧
        ∀ k : ℕ, 1 ≤ k → FixedLabels g χ k := by
  obtain ⟨hw,f,p⟩ := theorem_A.2 g hc hs hn hm
  refine ⟨hw,f,?_⟩
  intro T hT hmax
  obtain ⟨Φ,χ,hv,fin,q⟩ := p T hT hmax
  obtain ⟨_,_,_,_,_,_,_,fix⟩ := q (1/24) (by norm_num) (by norm_num)
  exact ⟨Φ,χ,hv,fin,fix⟩

/-- The proposition preserves any exponent supplied by the labelled event
estimate. Enlarging the constant absorbs the time-marginal coefficient. -/
theorem p_tv_of_label_rate (I : VP.Picard.Initial) {T ε C d : ℝ}
    (ht : 0 < T) (hT : T ≤ I.T₀) (hε : 0 < ε) (hu : ε < 1/12) (hd : 0 < d)
    (hr : (I.ref ht hT).LabelRate I.μ ε C d) :
    TVConclusion I.p I.full.f (I.ref ht hT).path ε (max C I.tvConst) d := by
  obtain ⟨marg,lim,one⟩ := I.proposition_tv ht hT hε hu hd hr
  have paths_ok (k : ℕ) (hk : 1 ≤ k) : FixedLabels I.p (I.ref ht hT).path k :=
    recover hk (fixed_paths (Statement.fixed I ht hT (lim k).1 (lim k).2
      (fun n hn => one n k hn hk)))
  refine ⟨?_,fun k hk => (paths_ok k hk).1,
    fun n k hn hk hkn => (paths_ok k hk).2 n (max_le hn hkn)⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 marg
  refine ⟨max 2 m,le_max_left _ _,?_⟩
  intro n hn k hk hkn
  have pos : 0 < n := hk.trans hkn
  rw [time_eq,Statement.timeTV_eq I pos]
  exact (hm n ((le_max_right 2 m).trans hn) pos k hk hkn).trans
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))

/-- The proposition on total variation. The labelled error estimate
is derived for the given independent sample, with no extra hypothesis. -/
theorem p_tv : PropositionTV := by
  intro g hc hs hn hm
  have nn := Statement.pointwise hs hn
  let I : VP.Picard.Initial := ⟨g,hc,hs,nn,Statement.probability nn hm⟩
  have e : window g = I.T₀ := Statement.window_eq I
  refine ⟨I.T_pos.trans_eq e.symm,I.full.f,?_⟩
  intro T ht bound
  have hT := bound.trans_eq e
  let B := I.ref ht hT
  refine ⟨B.Φ,B.path,vlasov_of_continuum (Statement.continuum I ht hT),
    Statement.finite_observables I ht hT,?_⟩
  intro ε hε hu
  obtain ⟨C,d,_,hd,hr⟩ := Rates.label_rate I ht hT hε
  exact ⟨d,max C I.tvConst,hd,I.tvConst_pos.trans_le (le_max_right _ _),
    p_tv_of_label_rate I ht hT hε hu hd hr⟩

end
end NewtonI.Specification.Paper

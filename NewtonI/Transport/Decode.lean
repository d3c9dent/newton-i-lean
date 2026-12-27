import NewtonI.Transport.Dual
import NewtonI.Transport.Resolution

/-! Returning to the initial physical variables. The first marginal
is the label law and the second is the original continuous density. -/
open Set Function MeasureTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.Transport
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 8192

variable {J n : ℕ} {R : ℝ} {x : Fin n → PhasePoint}
    {μ : Measure PhasePoint} [IsProbabilityMeasure μ]

lemma decoded_law (μ : Measure PhasePoint) (R : ℝ) (J : ℕ) :
    (lifted μ R J).map read = μ := by
  rw [lifted,Measure.map_map (read_meas _) (inject_meas _ _ _)]
  simp [comp_def,read_inject]

lemma decoded_labels (hn : 0 < n) {d : Space J → Fin n}
    (md : Measurable d) (hd : LeftInverse d (tagged R J x)) :
    (empirical hn (tagged R J x)).map d = labels hn := by
  rw [empirical,Measure.map_map md (measurable_of_countable _),hd.id,Measure.map_id]

omit [IsProbabilityMeasure μ] in
lemma lifted_ae (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (J : ℕ) :
    ∀ᵐ u ∂lifted μ R J, ‖read u‖ ≤ R ∧ inject R J 0 (read u) = u := by
  have hm := (measurableSet_le (read_meas J).norm (measurable_const (a:=R))).inter
    (measurableSet_eq_fun ((inject_meas R J 0).comp (read_meas J)) measurable_id)
  apply (ae_map_iff (inject_meas R J 0).aemeasurable hm).mpr
  filter_upwards [hμ] with y hy
  simp [read_inject,hy]

def initialCost (x : Fin n → PhasePoint) (z : Fin n × PhasePoint) := ‖x z.1-z.2‖^2

lemma initial_meas (x : Fin n → PhasePoint) : Measurable (initialCost x) :=
  (((measurable_of_countable x).comp measurable_fst).sub measurable_snd).norm.pow_const _

omit [IsProbabilityMeasure μ] in
theorem decode (hn : 0 < n) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (hx : ∀ i, ‖x i‖ ≤ R)
    (g : Joint (empirical hn (tagged R J x)) (lifted μ R J))
    (hi : Integrable (fun p => dist p.1 p.2) g.P) :
    ∃ q : Joint (labels hn) μ, Integrable (initialCost x) q.P ∧
      (∫ z, initialCost x z ∂q.P) ≤ 12*R^2*((∫ p, dist p.1 p.2 ∂g.P)+w J) := by
  obtain ⟨d,md,hd⟩ := decoder hn R J x
  let F (z : Space J × Space J) := (d z.1,read z.2)
  have hm : Measurable F := (md.comp measurable_fst).prodMk ((read_meas J).comp measurable_snd)
  let q := (g.push md (read_meas J)).castTo (decoded_labels hn md hd) (decoded_law μ R J)
  have he : q.P = g.P.map F := rfl
  have he' : ∀ᵐ p ∂g.P, initialCost x (F p) ≤ 12*R^2*(dist p.1 p.2+w J) := by
    filter_upwards [g.ae_left (empirical_ae hn _),g.ae_right (lifted_ae hμ J)] with p hp hp'
    obtain ⟨i,hi⟩ := hp
    have hh := lift_gap (hx i) hp'.1 J (tag J i) 0
    change ‖x (d p.1)-read p.2‖^2 ≤ _
    rw [show d p.1 = i by rw [← hi,hd i]]
    rwa [show inject R J (tag J i) (x i) = p.1 from hi,hp'.2] at hh
  have hint := (hi.add (integrable_const (w J))).const_mul (12*R^2)
  have hF : Integrable (fun p => initialCost x (F p)) g.P := by
    apply hint.mono' ((initial_meas x).comp hm).aestronglyMeasurable
    filter_upwards [he'] with p hp
    rw [Real.norm_eq_abs,comp_apply,initialCost,abs_of_nonneg (sq_nonneg _)]
    exact hp
  refine ⟨q,?_,?_⟩
  · rw [he]
    exact (integrable_map_measure (initial_meas x).aestronglyMeasurable hm.aemeasurable).mpr hF
  rw [he,integral_map hm.aemeasurable (initial_meas x).aestronglyMeasurable]
  apply (integral_mono_ae hF hint he').trans_eq
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi (integrable_const _)]
  simp

def planConstant (R : ℝ) := 12*R^2*(17+8*R)

theorem initial_plan (hn : 0 < n) (hR : 1 ≤ R) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ R) (hz : x ∈ meshGood hn μ R) :
    ∃ q : Joint (labels hn) μ, Integrable (initialCost x) q.P ∧
      (∫ z, initialCost x z ∂q.P) ≤ planConstant R * width n^2 := by
  obtain ⟨g,hi,hg⟩ := encoded hn hR hμ hx (depth hn)
  obtain ⟨q,hq,hb⟩ := decode hn hμ hx g hi
  refine ⟨q,hq,hb.trans ?_⟩
  rw [planConstant,mul_assoc (12*R^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : Z μ R (depth hn) x ≤ 9*width n^2 := hz
  have hr := mul_le_mul_of_nonneg_right (depth_bound hn) (by linarith : 0 ≤ R)
  linarith only [hh,hg,hr,depth_bound hn]

end
end NewtonI.Transport

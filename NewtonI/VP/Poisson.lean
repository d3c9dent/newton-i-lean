import NewtonI.VP.Transport
import CoulombR3.Section2.FieldLimit
import CoulombR3.Section2.FieldNorm

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
CoulombClassical, DensityWindow. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background
open MeasureTheory Set
noncomputable section
open scoped RealInnerProductSpace
namespace NewtonI.VP
def attractiveK : R3 →L[ℝ] ℝ →L[ℝ] R3 :=
  scalarK.comp (-ContinuousLinearMap.id ℝ R3)

theorem attractive_sym {R C T : ℝ} {f : ℝ → PhasePoint → ℝ}
    {d : ℝ → PhasePoint → PhasePoint →L[ℝ] ℝ} (D : CompactJet R C T d)
    {t : ℝ} (ht : t ∈ Icc 0 T) (H : CompactJet R C T f)
    (hd : ∀ z, HasFDerivAt (f t) (d t z) z) (x u v : R3) :
    ⟪convK (liftK attractiveK) d t x u,v⟫ = ⟪u,convK (liftK attractiveK) d t x v⟫ := by
  have e : convK (liftK attractiveK) d t x = -convK (liftK scalarK) d t x := by
    unfold convK
    rw [← integral_neg]
    congr 1
    funext z
    ext1 w
    change d t (flipAt x z) (incX w) • (-coulombK z.1) =
      -(d t (flipAt x z) (incX w) • coulombK z.1)
    rw [smul_neg]
  rw [e]
  change ⟪-(convK (liftK scalarK) d t x u),v⟫ = ⟪u,-(convK (liftK scalarK) d t x v)⟫
  rw [inner_neg_left,
    inner_neg_right,jacobian_sym D ht H hd]
end NewtonI.VP
end

/- CoulombClassical -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000

set_option synthInstance.maxSize 8192

def selfField (f : ℝ → PhasePoint → ℝ) (t : ℝ) (x : R3) :=
  ∫ z : PhasePoint, f t z • gravity (x-z.1)

theorem selfField_eq (f : ℝ → PhasePoint → ℝ) : selfField f = convK attractiveK f := by
  funext t x
  have h := (flip_vol x).integral_comp (flipAt x).measurableEmbedding (term attractiveK f t x)
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [term,flip_twice]
  rfl

/-- The classical solution on the prescribed positive time window. -/
structure ClassicalDensity (T : ℝ) where
  f : ℝ → PhasePoint → ℝ
  c₀ : ℝ
  cf : ℝ
  hc₀ : 1 ≤ c₀
  hcf : 0 < cf
  fc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)
  df : ℝ → PhasePoint → (ℝ × PhasePoint) →L[ℝ] ℝ
  derivative : ∀ t ∈ Ioo 0 T, ∀ z, HasFDerivAt (uncurry f) (df t z) (t,z)
  vlasov : ∀ t ∈ Ioo 0 T, ∀ z, df t z (1,z.2,selfField f t z.1) = 0
  phaseD : ℝ → PhasePoint → PhasePoint →L[ℝ] ℝ
  phaseDeriv : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (f t) (phaseD t z) z
  derivBound : ∀ t ∈ Icc 0 T, ∀ z, ‖phaseD t z‖ ≤ cf
  nonneg : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ f t z
  bounded : ∀ t ∈ Icc 0 T, ∀ z, f t z ≤ cf
  support : ∀ t ∈ Icc 0 T, ∀ z, f t z ≠ 0 → ‖z.1‖ + ‖z.2‖ ≤ c₀
  prob : IsProbabilityMeasure (phaseDensity (f 0))
  phaseC : ContinuousOn (uncurry phaseD) (Icc 0 T ×ˢ univ)
  phaseDD : ℝ → PhasePoint → PhasePoint →L[ℝ] PhasePoint →L[ℝ] ℝ
  phaseDeriv2 : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (phaseD t) (phaseDD t z) z
  phaseC2 : ContinuousOn (uncurry phaseDD) (Icc 0 T ×ˢ univ)
  derivBound2 : ∀ t ∈ Icc 0 T, ∀ z, ‖phaseDD t z‖ ≤ cf

namespace ClassicalDensity
variable {T : ℝ} (P : ClassicalDensity T)

theorem jet : CompactJet P.c₀ P.cf T P.f := by
  refine ⟨P.hcf.le,P.fc,fun t ht z => ?_,fun t ht z hz => ?_⟩
  · rw [Real.norm_of_nonneg (P.nonneg t ht z)]
    exact P.bounded t ht z
  · rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg z.2))
      (le_add_of_nonneg_left (norm_nonneg z.1))).trans (P.support t ht z hz)

theorem jetD : CompactJet P.c₀ P.cf T P.phaseD :=
  P.jet.next P.phaseDeriv P.phaseC P.derivBound

theorem jetDD : CompactJet P.c₀ P.cf T P.phaseDD :=
  P.jetD.next P.phaseDeriv2 P.phaseC2 P.derivBound2

def J := convK (liftK attractiveK) P.phaseD
def Hess := convK (liftK (liftK attractiveK)) P.phaseDD
def D₀ (t : ℝ) := ⨆ x, ‖fderiv ℝ (selfField P.f t) x‖

theorem poisson_int {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (fun z : PhasePoint => P.f t z • gravity (x-z.1)) := by
  have h := P.jet.int attractiveK ht x
  refine (((flip_vol x).integrable_comp h.1).mpr h).congr (Eventually.of_forall fun z => ?_)
  simp only [comp_apply,term,flip_twice]
  rfl

theorem ce : ContinuousOn (uncurry (selfField P.f)) (Icc 0 T ×ˢ univ) := by
  rw [selfField_eq]
  exact P.jet.joint attractiveK
theorem cj : ContinuousOn (uncurry P.J) (Icc 0 T ×ˢ univ) := P.jetD.joint _
theorem ch : ContinuousOn (uncurry P.Hess) (Icc 0 T ×ˢ univ) := P.jetDD.joint _
theorem de (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) :
    HasFDerivAt (selfField P.f t) (P.J t x) x := by
  rw [selfField_eq]
  exact P.jet.deriv attractiveK P.phaseDeriv P.jetD ht x
theorem dj (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) :
    HasFDerivAt (P.J t) (P.Hess t x) x :=
  P.jetD.deriv _ P.phaseDeriv2 P.jetDD ht x
theorem sym (t : ℝ) (ht : t ∈ Icc 0 T) (x u v : R3) :
    ⟪P.J t x u,v⟫ = ⟪u,P.J t x v⟫ :=
  attractive_sym P.jetD ht P.jet (P.phaseDeriv t ht) x u v

def boundK {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : R3 →L[ℝ] G →L[ℝ] E) (C R : ℝ) :=
  ‖L‖ * C * ((∫ z, nearK R z) + ∫ z, farK R z)
def M := max 0 (max (boundK attractiveK P.cf P.c₀) (max (boundK (liftK attractiveK) P.cf P.c₀)
    (boundK (liftK (liftK attractiveK)) P.cf P.c₀)))
theorem be (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) : ‖selfField P.f t x‖ ≤ P.M := by
  rw [selfField_eq]
  exact (P.jet.bound attractiveK ht x).trans (le_max_of_le_right (le_max_left _ _))
theorem bj (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) : ‖P.J t x‖ ≤ P.M :=
  (P.jetD.bound (liftK attractiveK) ht x).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
set_option maxHeartbeats 5000000 in
theorem bh (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) : ‖P.Hess t x‖ ≤ P.M := by
  unfold M Hess
  apply le_max_of_le_right
  apply le_max_of_le_right
  apply le_max_of_le_right
  unfold boundK
  exact P.jetDD.bound _ ht x

theorem d_eq (t : ℝ) (ht : t ∈ Icc 0 T) : P.D₀ t = ⨆ x, ‖P.J t x‖ := by
  unfold D₀
  simp_rw [(P.de t ht _).fderiv]

theorem bd (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) : ‖P.J t x‖ ≤ P.D₀ t := by
  rw [P.d_eq t ht]
  exact le_ciSup (show BddAbove (range fun x => ‖P.J t x‖) from
    ⟨P.M,by rintro _ ⟨y,rfl⟩; exact P.bj t ht y⟩) x

def positive {a : ℝ} (ha : 0 < a) (hat : a ≤ T) (ht : T ≤ 1)
    (budget : ∫ t in Icc 0 T, (t+a)*P.D₀ t ≤ 1/16) : NewtonData a T where
  ha := ha
  haT := hat
  hT := ht
  E := selfField P.f
  J := P.J
  Hess := P.Hess
  C := P.M
  D := P.D₀
  pos := le_max_left _ _
  nn t h := (norm_nonneg _).trans (P.bd t h 0)
  integrable := (sup_integrable (ha.le.trans hat) P.cj P.bj).congr_fun
    (fun t h => (P.d_eq t h).symm) measurableSet_Icc
  budget := budget
  ce := P.ce
  cj := P.cj
  de := P.de
  dj := P.dj
  be := P.be
  bj := P.bj
  bd := P.bd
  bh := P.bh
  sym := P.sym
  f := P.f
  c₀ := P.c₀
  cf := P.cf
  hc₀ := P.hc₀
  hcf := P.hcf
  fc := P.fc
  df := P.df
  derivative := P.derivative
  vlasov := P.vlasov
  phaseD := P.phaseD
  phaseDeriv := P.phaseDeriv
  derivBound := P.derivBound
  nonneg := P.nonneg
  bounded := P.bounded
  support := P.support
  prob := P.prob
  poisson _ h x := ⟨P.poisson_int h x,rfl⟩

end ClassicalDensity
end
end NewtonI.VP
end

/- DensityWindow -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000

namespace ClassicalDensity
variable {T : ℝ} (P : ClassicalDensity T)

def shorten {s : ℝ} (h : s ≤ T) : ClassicalDensity s where
  f := P.f
  c₀ := P.c₀
  cf := P.cf
  hc₀ := P.hc₀
  hcf := P.hcf
  fc := P.fc.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl)
  df := P.df
  derivative t ht := P.derivative t ⟨ht.1, ht.2.trans_le h⟩
  vlasov t ht := P.vlasov t ⟨ht.1, ht.2.trans_le h⟩
  phaseD := P.phaseD
  phaseDD := P.phaseDD
  phaseC := P.phaseC.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl)
  phaseC2 := P.phaseC2.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl)
  prob := P.prob
  phaseDeriv t ht := P.phaseDeriv t (Icc_subset_Icc_right h ht)
  derivBound t ht := P.derivBound t (Icc_subset_Icc_right h ht)
  nonneg t ht := P.nonneg t (Icc_subset_Icc_right h ht)
  bounded t ht := P.bounded t (Icc_subset_Icc_right h ht)
  support t ht := P.support t (Icc_subset_Icc_right h ht)
  phaseDeriv2 t ht := P.phaseDeriv2 t (Icc_subset_Icc_right h ht)
  derivBound2 t ht := P.derivBound2 t (Icc_subset_Icc_right h ht)

theorem small_window (ht : 0 < T) :
    ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ s ≤ 1 ∧
      (∫ t in Icc 0 s, (t+s)*P.D₀ t) ≤ 1/16 := by
  have hm : 0 ≤ P.M := le_max_left _ _
  let s := min T (min 1 (1/(32*(P.M+1))))
  have hs : 0 < s := by unfold s; positivity
  have hst : s ≤ T := min_le_left .. 
  have h1 : s ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have h2 : s * (32*(P.M+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨s,hs,hst,h1,?_⟩
  have hi : IntegrableOn P.D₀ (Icc 0 s) :=
    ((sup_integrable ht.le P.cj P.bj).congr_fun
      (fun t h => (P.d_eq t h).symm) measurableSet_Icc).mono_set (Icc_subset_Icc_right hst)
  have hmul : IntegrableOn (fun t => (t+s)*P.D₀ t) (Icc 0 s) :=
    hi.continuousOn_mul (continuousOn_id.add continuousOn_const) isCompact_Icc
  refine (setIntegral_mono_on hmul (integrableOn_const (C := 2*P.M)
    isCompact_Icc.measure_lt_top.ne) measurableSet_Icc ?_).trans ?_
  · intro t h
    have hu := Icc_subset_Icc_right hst h
    rw [P.d_eq _ hu]
    exact mul_le_mul (by linarith [h.2]) (ciSup_le (P.bj _ hu))
      ((norm_nonneg _).trans (le_ciSup (show BddAbove (range fun x => ‖P.J t x‖) from
        ⟨P.M,by rintro _ ⟨x,rfl⟩; exact P.bj _ hu x⟩) 0)) (by norm_num)
  · rw [setIntegral_const,Real.volume_real_Icc_of_le hs.le,smul_eq_mul]
    linarith

theorem has_background (ht : 0 < T) :
    ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : NewtonData s s, B.f = P.f ∧ B.E = selfField P.f := by
  obtain ⟨s,h,l,u,b⟩ := P.small_window ht
  exact ⟨s,h,l,(P.shorten l).positive h le_rfl u b,rfl,rfl⟩
end ClassicalDensity
end
end NewtonI.VP
end

import CoulombR3.Section3.DiagonalMatrix
import CoulombR3.Section3.DiagonalTrip
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter
open scoped Interval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b t : ℝ} {f g F G : ℝ → E}


variable {s : ℝ} {J : Family V} {I : Trip s} {k : Kernel V} {A : Field V E}
  {R : Op (E × E)}

def Limited (k : Kernel V) (s : ℝ) :=
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e t, t ∈ Icc 0 s → k e t ≤ ENNReal.ofReal L

def Coeff (k : Kernel V) (s : ℝ) (J : Family V) (A : Field V E) : Prop :=
  ∀ e ∈ J, StronglyMeasurable (A e) ∧ ∀ t ∈ Icc 0 s, ‖A e t‖ₑ ≤ 2*k e t

def signed (I : Trip s) (A : Field V E) : Field V E :=
  fun e t => I.sign • A e (I.atTime t)

def totalField (J : Family V) (M : Field V E) (t : ℝ) : Op E := ∑ e ∈ J, M e t

def generator (I : Trip s) (J : Family V) (A : Field V E) (t : ℝ) :=
  block I.sign (totalField J (signed I A) t)

def Transfer (I : Trip s) (J : Family V) (A : Field V E) (R : Op (E × E)) :=
  ∃ Φ, Fundamental I.duration (generator I J A) Φ ∧ R = Φ I.duration

omit [Fintype V] [CompleteSpace E] in
lemma signed_enorm (I : Trip s) (A : Field V E) (e : Sym2 V) (t : ℝ) :
    ‖signed I A e t‖ₑ = ‖A e (I.atTime t)‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,signed,norm_smul,Real.norm_eq_abs,I.unit,one_mul]

omit [Fintype V] [CompleteSpace E] in
lemma Coeff.ready (p : Coeff k s J A) (bk : Limited k s) (I : Trip s) :
    ∃ K, Driver I.duration (generator I J A) K := by
  obtain ⟨L,hl,b⟩ := bk
  have m : StronglyMeasurable (totalField J (signed I A)) := by
    apply Finset.stronglyMeasurable_fun_sum (f:=signed I A)
    intro e he
    exact (stronglyMeasurable_const (b:=I.sign)).smul ((p e he).1.comp_measurable
      (show Measurable I.atTime by unfold Trip.atTime; fun_prop))
  refine ⟨max 1 (J.card*(2*L)),I.nn,by positivity,?_,?_⟩
  · have cont : Continuous (fun M : Op E => block I.sign M) := by
      let P : ((E × E →L[ℝ] E) × (E × E →L[ℝ] E)) ≃ₗᵢ[ℝ] Op (E × E) :=
        ContinuousLinearMap.prodₗᵢ ℝ
      have c : Continuous (fun M : Op E =>
          (I.sign • ContinuousLinearMap.snd ℝ E E,M.comp (ContinuousLinearMap.fst ℝ E E))) := by
        fun_prop
      exact P.continuous.comp c
    exact cont.comp_stronglyMeasurable m
  intro t ht
  apply (block_bound I.sign _).trans
  rw [I.unit]
  apply max_le_max le_rfl
  unfold totalField
  apply (norm_sum_le ..).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro e he
  have u := (p e he).2 _ (I.mem t ht)
  have q := u.trans (mul_le_mul' le_rfl (b e _ (I.mem t ht)))
  rw [← signed_enorm I A e t,← ofReal_norm,← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at q
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp q

omit [Fintype V] in
theorem transfer_exists_unique (p : Coeff k s J A) (bk : Limited k s) (I : Trip s) :
    ∃! R, Transfer I J A R := by
  obtain ⟨K,h⟩ := p.ready bk I
  obtain ⟨Φ,e,m⟩ := h.fundamental
  refine ⟨Φ I.duration,⟨Φ,⟨e,m⟩,rfl⟩,?_⟩
  rintro _ ⟨Ψ,u,rfl⟩
  exact Fundamental.unique h u ⟨e,m⟩ ⟨I.nn,le_rfl⟩

omit [Fintype V] in
lemma Transfer.det [FiniteDimensional ℝ E] (p : Transfer I J A R) : R.det = 1 := by
  obtain ⟨Φ,e,rfl⟩ := p
  exact block_det (A:=totalField J (signed I A)) (d:=I.sign) I.nn e _ ⟨I.nn,le_rfl⟩

def Transfer.run (p : Transfer I J A R) (q : Coeff k s J A) (x : E × E) :
    Run V E k s J I.duration x (R x) := by
  let Φ := p.choose
  have e : Fundamental I.duration (generator I J A) Φ := p.choose_spec.1
  have r : R = Φ I.duration := p.choose_spec.2
  have sol := e.solution x
  let X := fun t => (Φ t x).1
  let W := fun t => (Φ t x).2
  refine ⟨fun _ => I.slot,signed I A,X,W,fun t => I.sign*t,fun _ => I.sign,
    I.nn,mul_zero _,fun _ => I.unit.le,by simp [X,W,e.1],by simp [X,W,r],?_,?_,?_,?_⟩
  · intro z hz t ht
    unfold twice pulled
    rw [signed_enorm,I.pull _ _ ht]
    exact (q z hz).2 _ (I.mem t ht)
  · exact ⟨intervalIntegrable_const,fun t _ => by
      rw [intervalIntegral.integral_const,smul_eq_mul]; ring⟩
  · exact sol.map (ContinuousLinearMap.fst ℝ E E)
  apply (sol.map (ContinuousLinearMap.snd ℝ E E)).congr I.nn
  intro t _
  change (∑ z ∈ J, signed I A z t) (X t) = ∑ z ∈ J, signed I A z t (X t)
  exact map_sum (ContinuousLinearMap.apply ℝ E (X t)) _ _

end
end CoulombR3.Section3.Diagonal

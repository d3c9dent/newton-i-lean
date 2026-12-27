import NewtonI.Seed.Collect

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

variable {ι : Type} [Fintype ι] {m₀ : Menu A bg h₀ k} {owner : Owners A.n bg h₀ k ι}
  {b : ℝ≥0∞} {o₁ : ι} {j₁ : Fin k} {pr : (X y).Prescribed Mp}

def Explained (M : Menu A bg h₀ k) (P : Trial A) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (y : Sample A.n) :=
  ∃ (ι : Type) (_ : Fintype ι) (ass : Owners A.n bg h₀ k ι) (fee : ι → ℝ≥0∞),
    1 ≤ ∑ i, min (fee i) 1 ∧ ∀ i, fee i ≠ 0 → Covered M P ch Mp y ass i (fee i)

def occurs (M : Menu A bg h₀ k) (X : Sample A.n → Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) :=
  {y | Explained M (X y) ch Mp y}

variable (w : Venue X E ch Mp C₀ C a) (b₀ : Stop.Known X (qChoice bg err h₀) σ)
include w b₀

lemma markov (sb : StampBudget ch A.n) (M : Menu A bg h₀ k) :
    (priorLaw A).restrict E (occurs M X ch Mp) ≤
      ∑ j, ∑ s, ∫⁻ y, line b₀ E ch Mp M y j s ∂priorLaw A := by
  have b (j : Fin k) (s : RoutesOf bg h₀ A.n) :
      Measurable fun y => line b₀ E ch Mp M y j s := sumB w b₀ _ _
  have u (j : Fin k) : Measurable (fun y => ∑ s, line b₀ E ch Mp M y j s) :=
    Finset.measurable_sum _ (fun s _ => b j s)
  have m : Measurable (total b₀ E ch Mp M) := Finset.measurable_sum _ (fun i _ => u i)
  refine (measure_mono_ae ?_).trans
    ((meas_ge_le_lintegral_div m.aemeasurable one_ne_zero ENNReal.one_ne_top).trans ?_)
  · filter_upwards [ae_restrict_mem w.meas] with y hy
    rintro ⟨I,i,ass,h,l,k⟩
    exact pooled b₀ w.toPopulation hy sb ass h l k
  rw [div_one]
  refine (setLIntegral_le_lintegral E _).trans ?_
  unfold total
  rw [lintegral_finsetSum _ (fun i _ => u i)]
  exact Finset.sum_le_sum fun i _ => (lintegral_finsetSum _ (fun s _ => b i s)).le

omit w b₀ in
lemma sum_coeff {L N u : ℝ} (l : 0 < L) (n : 0 < N) (x : (k:ℝ) ≤ N^(u/2)) :
    (∑ _ : Fin k, ENNReal.ofReal (L * N^(-8*u+u/2))) ≤ ENNReal.ofReal (L * N^(-7*u)) := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ L*N^(-8*u+u/2))).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add n,show u/2+(-8*u+u/2) = -7*u by ring]

omit w b₀ in
theorem p_seedprob_on (F : NewtonBackground) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = F →
       ∀ (X : Sample A.n → Trial A) E C, Venue X E ch Mp C₀ C a →
        ∀ {k : ℕ}, (k:ℝ) ≤ (n:ℝ)^(seedTau bg/2) →
         ∀ M : Menu A bg h₀ k, SuitableOn X ch Mp C₀ C a M →
          priorLaw A (E ∩ occurs M X ch Mp) ≤ ENNReal.ofReal (L * (n:ℝ)^(-7*seedTau bg)) := by
  obtain ⟨J,f⟩ := quote F ch Mp C₀ a
  obtain ⟨L,l,h⟩ := Specification.route_sum (scaleRange bg h₀) (price_finite f).1
    (win bg) (2 + ceiling bg) (allowanceU bg Mp ch.B)
    (show 0 < seedTau bg/2 by have := seedTau_pos bg;positivity)
  refine ⟨L,l,?_⟩
  filter_upwards [seedAllow ch a,stamp_budget ch] with n a₁ sb
  intro A hn m X E C w k small M cost
  subst n F
  obtain ⟨σ,b⟩ := w.read
  have p : 0 < (A.n:ℝ) := by linarith only [w.allow.ge]
  rw [inter_comm,← Measure.restrict_apply' w.meas]
  refine (markov w b sb M).trans (le_trans ?_ (sum_coeff l p small))
  refine Finset.sum_le_sum fun j _ => ?_
  apply h A.n (blockCount A.n) (Nat.cast_pos.mp p) (one_le_blockCount w.allow.ge)
  rintro ⟨H,t⟩
  exact valid_cost w b a₁ f (cost H t j)

omit w b₀ in
theorem p_seedprob (F : NewtonBackground) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = F →
       ∀ (X : Sample A.n → Trial A) E C, Venue X E ch Mp C₀ C a →
        ∀ {k : ℕ}, (k:ℝ) ≤ (n:ℝ)^(seedTau bg/2) →
         ∀ M : Menu A bg h₀ k, Suitable ch Mp C₀ C a M →
          priorLaw A (E ∩ occurs M X ch Mp) ≤ ENNReal.ofReal (L * (n:ℝ)^(-7*seedTau bg)) := by
  obtain ⟨L,l,h⟩ := p_seedprob_on F ch Mp C₀ a
  refine ⟨L,l,?_⟩
  filter_upwards [h] with n b
  intro A hn he X E C w k small M cost
  exact b hn he X E C w small M (fun H t j d => (cost H t j d).on)

end
end NewtonI.Seed



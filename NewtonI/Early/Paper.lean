import NewtonI.Early.Count

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Early
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Binary Physical Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t s τ ε : ℝ}
  {n : ℕ} {D : Setup} {x y : Two} {I : NewtonBackground} {err : ℝ} {h : 0 < err}
open Descent

def danger (A : Cover.Family) (bg : Background) (h : 0 < err) :=
  ⋃ e : Edge A.n, event A bg h e
def earlyC (I : NewtonBackground) (bg : Background) := 3 * I.Cf ^2 * ticket bg

lemma earlyC_pos (I : NewtonBackground) (bg : Background) : 0 < earlyC I bg := by
  have := ticket_pos bg; have := I.hCf
  unfold earlyC; positivity

lemma sum_price (I : NewtonBackground) (bg : Background) (hn : 1 ≤ (n:ℝ))
    (hl : 1 ≤ Real.log n) (d : ℝ) :
    (Fintype.card (Edge n):ℝ≥0∞) * ((count (Real.log n):ℝ≥0∞) * (cap I ^ 2 *
      ENNReal.ofReal (ticket bg * (n:ℝ)⁻¹^2 / (n:ℝ)^d))) ≤
      ENNReal.ofReal (earlyC I bg * Real.log n * (n:ℝ)^(-d)) := by
  have hp := zero_lt_one.trans_le hn
  have ha : (Fintype.card (Edge n):ℝ≥0∞) ≤ ENNReal.ofReal ((n:ℝ)^2) := by
    simpa using ENNReal.ofReal_le_ofReal (show (Fintype.card (Edge n):ℝ) ≤ (n:ℝ)^2 by
      exact_mod_cast edge_card n)
  have hb : (count (Real.log n):ℝ≥0∞) ≤ ENNReal.ofReal (3*Real.log n) := by
    have j := count_le (Real.log_nonneg hn)
    simpa using ENNReal.ofReal_le_ofReal (show (count (Real.log n):ℝ) ≤ 3*Real.log n by linarith)
  apply (mul_le_mul' ha (mul_le_mul_left hb _)).trans
  rw [cap,← ENNReal.ofReal_pow I.hCf.le,← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ 3*Real.log n),← ENNReal.ofReal_mul (sq_nonneg _)]
  apply le_of_eq
  congr 1
  rw [earlyC,Real.rpow_neg hp.le]
  field_simp

lemma early_bound (I : NewtonBackground) (hm : Matches bg A A.n)
    (pay : Paid bg err A.n) (hn : 1 ≤ (A.n:ℝ)) (hl : 1 ≤ Real.log A.n) (h : 0 < err) :
    product I.seedLaw A.n (danger A bg h) ≤
      ENNReal.ofReal (earlyC I bg * Real.log A.n * (A.n:ℝ)^(-df bg err)) := by
  unfold danger
  apply (measure_iUnion_fintype_le _ _).trans
  apply (Finset.sum_le_sum (fun e _ => event_bound I e hm pay hn h)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact sum_price I bg hn hl _

/-- Lemma l:earlydepth for any regular stopped prefix with an isolated
nonbinary passage. The event is estimated as an outer measure and
requires neither a chosen stopping time nor a restart of the i.i.d. law. -/
theorem l_earlydepth (I : NewtonBackground) (bg : Background) (h : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Cover.Family, A.n = n → Matches bg A n →
      product I.seedLaw A.n {x | ∃ R : Trial A, ∃ e : Edge A.n, R.q = qChoice bg err h ∧
        R.P.x = x ∧ R.Stopped ∧
        R.passing e ∧ R.G.Q e ≤ R.N^(-(7:ℝ)/25) ∧ R.G.θ e = R.N^(df bg err)} ≤
      ENNReal.ofReal (earlyC I bg * Real.log n * (n:ℝ)^(-df bg err)) := by
  filter_upwards [paid_eventual bg h,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1:ℝ)),(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ))] with n p hn hl A eq hm
  subst n
  apply le_trans _ (early_bound I hm p hn hl h)
  apply measure_mono
  rintro x ⟨R,e,c,r,s,a,y,u⟩
  exact mem_iUnion.mpr ⟨e,R,⟨c,s,a,y,u⟩,r⟩
end
end NewtonI.Early

import NewtonI.Bulk.Heavy

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Bulk
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D G L h ρ : ℝ}

open Physical.Trial
abbrev base (q : Settings) (n : ℕ) := (n:ℝ)^(-(1/2:ℝ)+q.γ)
abbrev top (q : Settings) (n : ℕ) := (n:ℝ)^(-(1/2:ℝ)+2*q.γ)
def span (n : ℕ) (r : ℝ) := Real.sqrt n * r * Real.sqrt (probeH n)

def expense (K : ℕ) (L G : ℝ) :=
  (1+2*K+pathCost K G)+(1+gron L*K*pathCost K G)+(1+2*gron L*K)

lemma gr_one (hL : 0 ≤ L) : 1 ≤ gron L :=
  le_add_of_nonneg_right (mul_nonneg hL (Real.exp_pos _).le)
lemma expense_major (K : ℕ) (hL : 0 ≤ L) (G : ℝ) :
    1 + 2*K + pathCost K G ≤ expense K L G ∧
    gron L*K*pathCost K G ≤ expense K L G ∧
    2*gron L*K ≤ expense K L G ∧ 1 ≤ expense K L G := by
  have hp := pathCost_nn K G
  have hg := zero_lt_one.trans_le (gr_one hL)
  have hk : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have ha : 0 ≤ gron L * K * pathCost K G := by positivity
  have hb : 0 ≤ 2*gron L*K := by positivity
  unfold expense
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

structure Size (q : Settings) (L G : ℝ) (n : ℕ) : Prop where
  log : 2 ≤ probeLog n
  scale : 1/probeH n + Real.log 2 ≤ q.γ * probeLog n
  slope : q.C₁*probeLog n * Real.sqrt (probeH n) + 1 ≤ (probeLog n)^2
  shift : 2*gron L*(q.C₁*probeLog n*Real.sqrt (probeH n))*probeH n ≤ 1
  small : 2*gron L*q.K * charge n (q.b n) (q.F n) ≤ base q n
  inverse : 4*(gron L*q.K)*(q.b n)^202 * probeLog n ≤ (n:ℝ)^(q.β/4)
  wide : expense q.K L G * (probeLog n)^2 * (q.b n)^100 * (n:ℝ)^(q.β/2) ≤
    span n (base q n)
  upper : top q n * probeLog n * Real.sqrt (probeH n) ≤ probeH n
  count : dyadicScaleCount n q.γ ≤ n

lemma h_le (hl : 1 ≤ probeLog n) : probeH n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num : -(4/5:ℝ) ≤ 0)
lemma log_root (hl : 1 ≤ probeLog n) : 1 ≤ probeLog n * Real.sqrt (probeH n) := by
  have hp := zero_lt_one.trans_le hl
  rw [probeH, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le,mul_comm,← Real.rpow_add_one hp.ne']
  exact Real.one_le_rpow hl (by norm_num)
lemma span_sq (n : ℕ) (h : 0 ≤ probeH n) (r : ℝ) :
    span n r ^ 2 = n*r^2*probeH n := by
  rw [span,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt h]

lemma span_mono (n : ℕ) {r s : ℝ} (h : r ≤ s) : span n r ≤ span n s :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

lemma span_base (q : Settings) (hn : 0 < (n:ℝ)) :
    span n (base q n) = (n:ℝ)^q.γ * Real.sqrt (probeH n) := by
  rw [span,base,Real.sqrt_eq_rpow,← Real.rpow_add hn]
  ring_nf

lemma over_log (hL : 0 ≤ L) (a : Size q L G n) (hb : 1 ≤ q.b n) (hn : 1 ≤ (n:ℝ))
    (h : base q n ≤ ρ) {B : ℝ} (hB : B ≤ expense q.K L G) :
    B * probeLog n * (n:ℝ)^(q.β/2) ≤ span n ρ := by
  have hp := zero_lt_one.trans_le hn
  have he := (expense_major q.K hL G).2.2.2
  have hl : 1 ≤ probeLog n := by linarith [a.log]
  have hc : 0 ≤ expense q.K L G := zero_le_one.trans he
  apply le_trans _ (a.wide.trans (span_mono n h))
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hp _).le
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb (n:=100)))
  exact mul_le_mul hB (le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0)) (zero_le_one.trans hl) hc


end
end NewtonI.Bulk

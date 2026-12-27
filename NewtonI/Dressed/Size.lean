import NewtonI.Dressed.Proposition

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {C c B α ξ : ℝ}

open Series
variable {q : Settings} {p p₁ k : ℕ}

def DiagSize (q : Settings) (p k : ℕ) (c ξ C : ℝ) (n : ℕ) :=
  Allowance n c ξ ∧ RepeatSize q n ∧ q.b n ^ k ≤ (n:ℝ)^(ξ/8) ∧
    C*((q.b n ^ p)^2*(n:ℝ)^(-q.test.chi/5)) ≤ 1/4

lemma diag_eventual (hc : 0 < c) (hu : c ≤ 1) (hx : 0 < ξ) (hy : ξ ≤ 1)
    (h : q.Fits p p₁) (hs : q.κ*k ≤ ξ/8) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, DiagSize q p k c ξ C n := by
  have hp : 0 < q.test.chi/5 - q.κ*p*2 := by
    have he := h.exponent
    unfold Settings.power at he
    push_cast at he
    linarith only [he,q.hk,mul_nonneg q.hk.le (Nat.cast_nonneg (α:=ℝ) p)]
  have hh := (((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul C).eventually
    (gt_mem_nhds (show C*0 < 1/4 by rw [mul_zero]; norm_num))
  filter_upwards [allowance_eventual hc hu hx hy,repeat_eventual q,hh,eventually_gt_atTop 1]
    with n hn hr hh hl
  have h₁ : 1 < (n:ℝ) := by exact_mod_cast hl
  have h₂ : 0 < (n:ℝ) := zero_lt_one.trans h₁
  refine ⟨hn,hr,?_,?_⟩
  · rw [Settings.b,← Real.rpow_mul_natCast h₂.le]
    exact Real.rpow_le_rpow_of_exponent_le h₁.le hs
  rw [Settings.b,← Real.rpow_mul_natCast h₂.le,← Real.rpow_mul_natCast h₂.le,
    ← Real.rpow_add h₂,show q.κ*p*(↑(2:ℕ):ℝ)+ -q.test.chi/5 =
      -(q.test.chi/5 - q.κ*p*2) by push_cast;ring]
  exact le_of_lt hh

lemma diag_admit (hC : 0 < C) (c ξ : ℝ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, Admits c ξ (C*z) := by
  have hh : Tendsto (fun z : ℝ => C*z) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [mul_zero] using (show Tendsto (fun z : ℝ => z) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) from
        tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_pos hC hz
  exact hh.eventually (admit_small c ξ)

abbrev diagSize (c ξ : ℝ) := DiagSize R.q (profilePower A) (diagPower A) c ξ (diagCost A) A.n

theorem diag_ready {P : Ranks} (s : R.Stopped) (h : P.ν = R.L.nu)
    (st : R.starStop P c B α ξ) (ha : Admits c ξ (diagCost A*R.P.a.A₀))
    (hn : R.diagSize c ξ) : R.DiagReady P c B α ξ (diagCost A) := by
  refine ⟨s,h,st,hn.2.1,(diag_pos A).le,?_,ha⟩
  rw [firstSmall,R.scale]
  exact hn.2.2.2

lemma diag_power (hn : R.diagSize c ξ) : A.b^diagPower A ≤ R.N^(ξ/8) := by
  rw [R.scale]; exact hn.2.2.1

end
end NewtonI.Physical.Trial

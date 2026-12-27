import NewtonI.Selection.Physical

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

variable (P : Ranks) {c B : ℝ}

def rankClear (c B : ℝ) := ∀ j ≤ P.r, R.rankZ P c B j < R.N ^ rankThreshold P.K P.δ j
abbrev rankTight (c B : ℝ) (j : ℕ) := R.rankZ P c B j = R.N ^ rankThreshold P.K P.δ j

lemma first_rank (hp : 0 < R.P.s) (prior : ∀ t ∈ Ico 0 R.P.s, (R.earlier t).rankClear P c B) :
    R.rankControl P c B := by
  intro j hj
  have h := isClosed_le (R.c_rankZ P c B j)
    (continuous_const (y:=R.N ^ rankThreshold P.K P.δ j))
  have hs : Ico 0 R.P.s ⊆ {t | (R.earlier t).rankZ P c B j ≤ R.N ^ rankThreshold P.K P.δ j} :=
    fun t ht => (prior t ht j hj).le
  have he := closure_minimal hs h
  rw [closure_Ico hp.ne] at he
  have hv := he (right_mem_Icc.mpr hp.le)
  change (R.earlier R.P.s).rankZ P c B j ≤ _ at hv
  rw [R.earlier_end] at hv
  exact hv

def Terminal (c B : ℝ) :=
  (∀ j, P.g ≤ j → j ≤ P.r → R.rankZ P c B j < R.N ^ rankThreshold P.K P.δ j) ∧
  ∀ D : ℝ, 100 ≤ D →
    (∑ H : Chart A,
      if stampedRank (R.marked P.ν) H.1 ≤ P.r ∧ D ≤ graphSizeD c B (Real.log R.N) H.1
      then R.paperWeight P c B H else 0) ≤ ((P.r:ℝ) + 1)^2 * R.N^(4 - D^2 / 100)

theorem proposition_terminal (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
    ∀ B : ℝ, 2 ≤ B → R.rankControl P c B → R.Terminal P c B := by
  filter_upwards [section_2_8 P.hk P.hd P.hu hc hc'] with n h
  intro A hn R B hb ctrl
  subst n
  have t := h (R.marked P.ν) hb P.ζ R.partW R.part_nn
  dsimp only at t
  rw [funext R.part_sum] at t
  exact t ctrl

lemma tight_low (h : R.rankControl P c B) (ht : R.Terminal P c B)
    (hn : ¬ R.rankClear P c B) : ∃ j < P.g, R.rankTight P c B j := by
  unfold rankClear at hn
  push Not at hn
  obtain ⟨j,hj,he⟩ := hn
  exact ⟨j,lt_of_not_ge fun t => (ht.1 j t hj).not_ge he,le_antisymm (h j hj) he⟩

end
end NewtonI.Physical.Trial

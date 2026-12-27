import NewtonI.Net.Components

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ}

open Mask
variable {β : ℝ}
def clean (i : Fin A.n) := ∀ e : Edge A.n, e.touch i → ¬ R.P.tiny e

lemma small_beta : R.q.β ≤ R.L.lamStar := Costs.beta_low R.L R.q.β_le

lemma clean_step (s : R.Stopped) (hβ : R.L.lamStar ≤ β) (h : R.clean i)
    (hj : (R.strong β).Adj i j) : R.clean j := by
  intro e he hb
  have hne := ((show i ≠ j ∧ R.N^β < weight R.G.w i j from hj).1)
  have hn : e ≠ Edge.make hne := fun heq => h e (by rw [heq]; exact Edge.first hne) hb
  have ha := Edge.adj_iff.mpr ⟨hn,j,he,Edge.second hne⟩
  have hh : R.N^β < weight R.G.w i j := hj.2
  rw [value _ hne] at hh
  exact hh.not_ge ((R.binary_neighbors s hb _ (R.adj.mpr ha)).trans
    (Real.rpow_le_rpow_of_exponent_le R.one hβ))

lemma clean_walk (s : R.Stopped) (hβ : R.L.lamStar ≤ β) (h : R.clean i)
    (q : (R.strong β).Walk i j) : R.clean j := by
  induction q with
  | nil => exact h
  | cons hj _ ih => exact ih (R.clean_step s hβ h hj)

lemma ordinary (s : R.Stopped) (hβ : R.L.lamStar ≤ β) (h : R.clean i) :
    (R.partialBlock β i).ordinary := by
  let L := enum (R.block β i)
  intro a b hab he
  have hadj : (R.strong β).Adj (L a) (L b) := of_decide_eq_true hab
  have hne : L a ≠ L b := L.injective.ne he
  obtain ⟨q⟩ := (mem_bulkStrongComponent _ _ _).mp (ordered_mem (S:=R.block β i) a)
  have hh := R.clean_walk s hβ h q
  have hl : 2*R.L.lam ≤ β := by linarith [R.L.hlamStar_lo,R.L.hlam_pos]
  have hw : R.N^β < weight R.G.w (L a) (L b) := hadj.2
  rw [Mask.value _ hne] at hw
  exact ⟨(R.proposition_local s).large _ ((Real.rpow_le_rpow_of_exponent_le R.one hl).trans hw.le),
    hh _ (Edge.first hne)⟩

lemma coarseK (hβ : R.L.lamStar ≤ β) : bulkK0 β ≤ R.q.K :=
  Nat.ceil_mono (div_le_div_of_nonneg_left (by norm_num) R.q.bp (R.small_beta.trans hβ))

lemma partial_error (s : R.Stopped) (hβ : R.L.lamStar ≤ β) (ht : R.trees β) (i : Fin A.n)
    (a : Fin (R.block β i).card) (hu : u ∈ R.P.J) :
    ‖(R.partialBlock β i).g a u‖ ≤ R.N^(-(1/2:ℝ)+4*β) := by
  have hn := R.small_beta.trans hβ
  have hp := R.q.bp.trans_le hn
  apply ((R.partialBlock β i).prebulk s (R.partial_sealed β i)
    (Real.rpow_le_rpow_of_exponent_le R.one hn) a hu).trans
  have hh := R.cost.power hp.le
  have ha : allowance A.n R.q.γ R.q.C₁ u ≤ R.M :=
    allowance_mono R.P.sample R.q.cost.le R.q.γ (R.P.full hu).2
  have hk : ((R.block β i).card:ℝ) ≤ R.q.K :=
    Nat.cast_le.mpr ((R.block_size ht hp i).trans (R.coarseK hβ))
  have hg := charge_nn A (R.N^β)
  apply le_trans _ (hh.trans (Real.rpow_le_rpow_of_exponent_le R.one
    (show -(1/2:ℝ)+R.L.rho/12+β/2 ≤ -(1/2:ℝ)+4*β by
      unfold LocalTestParams.rho LocalTestParams.sigma
      linarith [R.L.hlam_pos,R.L.hlamStar_lo])))
  change allowance A.n R.q.γ R.q.C₁ u + ((R.block β i).card + (R.q.K:ℝ))*charge A.n A.b (R.N^β)
    ≤ 2*(R.M+((R.q.K:ℝ)+1)*charge A.n A.b (R.N^β))
  linarith only [ha,mul_le_mul_of_nonneg_right hk hg,hg,R.cost.nn]

end
end NewtonI.Physical.Trial

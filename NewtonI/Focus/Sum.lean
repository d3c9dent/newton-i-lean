import NewtonI.Focus.Realized

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Focus
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R S : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {k c d Z : ℝ} {l : PairId A.n}

open CoulombR3.Section3 Words
variable {G : SimpleGraph (Fin A.n)} {D H : G.Subgraph} {r j₀ : ℕ} {p : ℝ}
  {P Q : Layer D H r j₀ (blockCount (A.n:ℝ)) p}

abbrev eventF (H : G.Subgraph) (p C : ℝ) :=
  supportF (one_le_blockCount R.P.sample) H (capFactor p R.eventW H) R.partW C

lemma RealLayer.cost_eq {R : Trial A} (a : R.RealLayer P) (C : ℝ) :
    P.F (one_le_blockCount R.P.sample) C = R.eventF H p C := by
  have he : P.mass = R.eventW := funext a.mass
  unfold Layer.F eventF
  rw [he,a.parts]

def fixedFee (k c d : ℝ) (r j₀ : ℕ) :=
  2*(max 1 A.T)^r * mixCost (2*R.mixFactor k) (R.blockFactor S k c)
    R.P.a.A₀ (Real.log R.N) r j₀ * R.N^(2*(Focus.power k+1)*d)

abbrev wordC (k c : ℝ) := 4*R.blockFactor S k c

abbrev priceWords (k : ℝ) (D H : G.Subgraph) (B : Set (PairId A.n)) (r M b : ℕ) :=
  value D H (R.regularSet S) B r M b (R.word S k) (R.commonTime S)

theorem WordData.sum {R S : Trial A} (w : R.WordData S k c d)
    {B : Set (PairId A.n)} (F : Frame D H B) (a : R.RealLayer P) (b : S.RealLayer Q)
    (hs : ∀ l ∈ support D, R.nonTiny l ∧ S.nonTiny l)
    (hn : (support H).card ≤ 200*blockCount R.N) (hp : 1 ≤ p)
    (M m : ℕ) (C : ℝ) (hC : complexity r M j₀ ≤ C) :
    R.priceWords S k D H B r M m ≤ ENNReal.ofReal (
      R.fixedFee S k c d r j₀ * (R.wordC S k c*R.P.a.A₀*Real.log R.N)^(support D).card *
        walkLn r (support D).card A.T * (R.liftZ⁻¹)^m *
          Real.sqrt (R.eventF H p C * S.eventF H p C)) := by
  have hp' : 0 ≤ Focus.power k+1 := by linarith [power_ge w.step]
  have hi := Words.integral F P Q (one_le_blockCount R.P.sample) hn hp (R.common_zero S)
    (R.common_T S) R.P.a.cost (log_pos_of_three_le R.P.sample)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (R.mixFactor_nn w.step))
    (zero_lt_one.trans_le (R.blockFactor_one S w.step c))
    R.wordBin R.bin_meas (R.bin_mono S) (R.regularSet S) M m C hC (R.word_meas S k)
    (R.wordCenters S) R.liftZ_one (fun l _ => by rw [R.moment_real S w.step]; exact ENNReal.ofReal_ne_top)
    (fun l => R.word_meas S (R.unitFee S k c l) l) (a.bound b w hs)
    (fun l _ => zero_le_one.trans (R.depth_one S hp' c l))
    (fun l hl _ ht => w.normalize (hs l hl).1 (hs l hl).2 ht)
    (R.product_depth S D w.agg₁ w.agg₂ hp')
  rw [a.cost_eq C,b.cost_eq C] at hi
  exact hi

end
end NewtonI.Physical.Trial

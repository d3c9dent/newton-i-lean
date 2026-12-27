import NewtonI.Focus.Width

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

structure RealLayer (P : Layer D H r j₀ (blockCount (A.n:ℝ)) p) : Prop where
  parts : P.w = R.partW
  width : P.h = R.eventH
  centers : P.τ = R.eventT
  iso : ∀ l ∈ P.U, R.G.isolated R.L (R.label l)

variable {R S}
namespace RealLayer
variable (a : R.RealLayer P)
include a

lemma mass (l : PairId A.n) : P.mass l = R.eventW l := by
  rw [Layer.mass,a.parts]
  exact R.part_sum l
lemma win (hl : l ∈ P.U) : P.width l = R.spread l := by
  funext t
  simp only [Layer.width,ite_eq_left hl,aFac,a.width,a.centers,spread]

lemma win_meas (l : PairId A.n) : Measurable (P.width l) := by
  by_cases h : l ∈ P.U
  · rw [a.win h]
    exact (R.spread_cont l).measurable
  have he : P.width l = fun _ => 0 := by funext t; simp [Layer.width,h]
  rw [he]
  exact measurable_const

lemma win_nn (l : PairId A.n) (t : ℝ) : 0 ≤ P.width l t := by
  by_cases h : l ∈ P.U
  · rw [a.win h]
    exact R.spread_nn _ _
  simp only [Layer.width,ite_eq_right h,le_refl]

lemma single (b : S.RealLayer Q) (w : R.WordData S k c d) (l : PairId A.n) :
    (∫⁻ t in R.commonSet S, R.normWord S k c l t * ENNReal.ofReal (P.width l t)) ≤
      ENNReal.ofReal (R.mixFactor k * Real.sqrt (P.mass l * Q.mass l)) := by
  by_cases h : l ∈ P.U
  · rw [a.win h,a.mass,b.mass]
    exact w.width (a.iso l h)
  simp [Layer.width,h]

lemma double (b : S.RealLayer Q) (w : R.WordData S k c d) (l : PairId A.n) :
    (∫⁻ t in R.commonSet S, R.normWord S k c l t * ENNReal.ofReal (P.width l t + Q.width l t)) ≤
      ENNReal.ofReal (2*R.mixFactor k * Real.sqrt (P.mass l * Q.mass l)) := by
  have hj : Measurable (fun t => R.normWord S k c l t * ENNReal.ofReal (P.width l t)) :=
    (R.word_meas S _ _).mul (a.win_meas l).ennreal_ofReal
  have hi := b.single a w.swap l
  rw [S.mix_same R,S.normWord_swap R,mul_comm (Q.mass l),commonSet,commonTime,min_comm] at hi
  simp only [ENNReal.ofReal_add (a.win_nn _ _) (b.win_nn _ _),mul_add]
  rw [lintegral_add_left hj,two_mul,add_mul,ENNReal.ofReal_add
    (mul_nonneg (R.mixFactor_nn w.step) (Real.sqrt_nonneg _))
    (mul_nonneg (R.mixFactor_nn w.step) (Real.sqrt_nonneg _))]
  exact add_le_add (a.single b w l) hi

theorem bound (b : S.RealLayer Q) (w : R.WordData S k c d)
    (hs : ∀ l ∈ support D, R.nonTiny l ∧ S.nonTiny l) :
    P.Bound Q (R.commonTime S) R.P.a.A₀ (Real.log R.N) (2*R.mixFactor k)
      (R.blockFactor S k c) R.wordBin (R.normWord S k c) := by
  refine ⟨fun l _ => a.double b w l,?_⟩
  intro l hl j
  let : DecidableEq (Fin A.n) := fun _ _ => Classical.propDecidable _
  obtain ⟨h,g⟩ := hs l (Finset.sdiff_subset hl)
  rw [Layer.two,Layer.two,a.parts,b.parts]
  exact w.block h g j

end RealLayer

end
end NewtonI.Physical.Trial

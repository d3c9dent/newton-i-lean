import NewtonI.Focus.Bin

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

open CoulombR3.Section3

abbrev blockFactor (k c : ℝ) := 1+blockBase k c * R.secantC S

lemma secantC_nn : 0 ≤ R.secantC S :=
  mul_nonneg (by norm_num) (add_nonneg (mul_nonneg R.RC_pos.le S.IC_nn)
    (mul_nonneg S.RC_pos.le R.IC_nn))

lemma blockFactor_one (hk : 0 ≤ k) (c : ℝ) : 1 ≤ R.blockFactor S k c :=
  le_add_of_nonneg_right (mul_nonneg (blockBase_nn hk c) (R.secantC_nn S))

lemma word_zone (hk : 0 ≤ k) (l : PairId A.n) (j : Fin (blockCount R.N)) :
    (∫⁻ t in R.commonSet S ∩ R.wordBin ⁻¹' {j}, R.word S k l t) =
      ENNReal.ofReal (k * ∫ t in R.tagZone S j, R.bare S l t) := by
  have hs : R.tagZone S j ⊆ R.commonSet S := fun _ ht => (R.zone_le S j ht).2
  have hi : IntegrableOn (R.bare S l) (R.tagZone S j) volume :=
    (R.bare_cont S l).integrableOn_Icc.mono_set hs
  rw [R.tag_eq S j,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.const_mul k)]
  · exact setLIntegral_congr_fun (R.zone_meas S j) (fun _ ht => R.word_eval S _ l (hs ht))
  exact Eventually.of_forall fun _ => mul_nonneg hk (R.bare_nn S _ _)

lemma WordData.block {R S : Trial A} (w : R.WordData S k c d)
    (h : R.nonTiny l) (g : S.nonTiny l) (j : Fin (blockCount R.N)) :
    (∫⁻ t in R.commonSet S ∩ R.wordBin ⁻¹' {j}, R.normWord S k c l t) ≤
    ENNReal.ofReal (R.blockFactor S k c * R.P.a.A₀ * Real.log R.N *
      Real.sqrt ((R.partW l j + prevWeight R.partW l j) *
        (S.partW l j + prevWeight S.partW l j))) := by
  have hp := R.unitFee_nn S w.step c l
  have hh := R.lemma_secant S w.left w.right w.tl w.tr w.cost h g
    (Nat.succ_pos j.val) (R.zone_meas S j) (R.zone_le S j)
  rw [R.both_part j l,S.both_part j l] at hh
  rw [normWord,R.word_zone S hp]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hh hp).trans ?_
  rw [bill,← mul_assoc,mul_assoc (R.blockFactor S k c)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ = R.unitFee S k c l * R.secantScale S (R.label l) (S.label l) *
      R.secantC S * R.Z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (w.price l) (R.secantC_nn S)).trans
        (le_add_of_nonneg_left zero_le_one)) R.Z_pos.le

end
end NewtonI.Physical.Trial

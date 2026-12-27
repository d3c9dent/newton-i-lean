import NewtonI.Fan.Kernel
import NewtonI.Fan.Scales
import NewtonI.Occupation.Cover

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net Fan
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

lemma tiny_exponents : R.L.nu ≤ gamma0/2 ∧ R.L.chi ≤ gamma0/2 := by
  have h := R.L.hlam_lt
  have h' := R.L.hnu_lt
  norm_num at h
  unfold LocalTestParams.chi gamma0
  constructor <;> linarith

lemma K_width : R.K ≤ width A.n :=
  R.ready.common.trans (Real.rpow_le_rpow_of_exponent_le R.one
    (R.tiny_exponents.2.trans (half_le_self gpos.le)))

lemma C_width : R.C ≤ width A.n := (Local.Edges.common_large R.unit_C).trans R.K_width

lemma close_volume (s : R.Stopped) (a : R.traceSize) (e : Edge A.n) (hp : 0 < p) :
    volume {t | t ∈ R.P.J ∧ (R.G.path e).r t ≤ p} ≤
      ENNReal.ofReal ((8*(width A.n)^6)*p*R.N^(1/3:ℝ)) := by
  let P := R.G.path e
  let B := fun j => P.J ∩ P.shell j ∩ {t | P.r t ≤ p}
  have h : {t | t ∈ R.P.J ∧ P.r t ≤ p} ⊆ ⋃ j ∈ Finset.range (bins P.N), B j := by
    intro t ht
    obtain ⟨j,hj,h'⟩ := P.exists_bin (P.scale_lower _ (P.clip_mem t)) (P.scale_upper _ (P.clip_mem t))
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,⟨ht.1,h'⟩,ht.2⟩⟩
  have hc : ((Finset.range (bins P.N)).card:ℝ) ≤ 4*width A.n := by
    rw [Finset.card_range]
    exact P.count_bins.trans (mul_le_mul_of_nonneg_left (R.ready.log.trans R.C_width) (by norm_num))
  have hn := R.nn
  have hw := zero_lt_one.trans_le (w_one (n:=A.n) R.one)
  apply (Occupation.cover _ _ (L:=2*(width A.n)^5*p*R.N^(1/3:ℝ)) h hc (by positivity) ?_).trans_eq
  · congr 1; ring
  intro j _
  rcases (B j).eq_empty_or_nonempty with hj | ⟨t,ht⟩
  · simp [hj]
  have hd : P.S ≤ dyad j := (P.scale_lower _ (P.clip_mem t)).trans ht.1.2.2
  apply (R.all_dist s a.1 e j _ hp).trans
  apply ENNReal.ofReal_le_ofReal
  rw [div_eq_mul_inv]
  apply mul_le_mul _ _ (inv_pos.mpr (dyad_pos j)).le (by positivity)
  · gcongr; exact R.C_width
  · apply (inv_anti₀ P.SS hd).trans_eq
    change (R.N^(-(1:ℝ)/3))⁻¹ = _
    rw [neg_div,Real.rpow_neg hn.le,inv_inv]

lemma near_bound (s : R.Stopped) (a : R.traceSize) (hij : i ≠ j)
    (hu : u ∈ R.P.J) (hl : 0 < p) :
    BTest (Icc 0 u) (fanScale R.N) p (R.P.X i) (R.P.X j) ≤
      ENNReal.ofReal (closeCost (width A.n)*R.N^(1/3:ℝ)/fanScale R.N) := by
  have hsub : Icc 0 u ⊆ R.P.J := Icc_subset_Icc_right hu.2
  have hw := zero_lt_one.trans_le (w_one (n:=A.n) R.one)
  rw [closeCost,show 40*width A.n^6=5*(8*width A.n^6) by ring]
  apply Fan.kernel R.nn (by positivity) hu.1 (Real.rpow_pos_of_pos R.nn _) hl
  · exact ((R.P.cX i).sub (R.P.cX j)).norm.mono hsub
  · exact fun _ ht => R.P.rr hij (hsub ht)
  intro d hd
  have h₁ := R.close_volume s a (Edge.make hij) hd
  apply le_trans _ h₁
  apply measure_mono
  intro t ht
  refine ⟨hsub ht.1,?_⟩
  change ‖R.P.X (Edge.make hij).l t - R.P.X (Edge.make hij).r t‖ ≤ d
  rcases Edge.orientation hij with h|h
  · rw [h.1,h.2];exact ht.2
  · rw [h.1,h.2,norm_sub_rev];exact ht.2

end
end NewtonI.Physical.Trial

import CoulombR3.Section2.CoulombClassical
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000

namespace ClassicalDensity
variable {T : ℝ} (P : ClassicalDensity T)

def shorten {s : ℝ} (h : s ≤ T) : ClassicalDensity s where
  f := P.f
  c₀ := P.c₀
  cf := P.cf
  hc₀ := P.hc₀
  hcf := P.hcf
  fc := P.fc.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl)
  df := P.df
  derivative t ht := P.derivative t ⟨ht.1, ht.2.trans_le h⟩
  vlasov t ht := P.vlasov t ⟨ht.1, ht.2.trans_le h⟩
  phaseD := P.phaseD
  phaseDD := P.phaseDD
  phaseC := P.phaseC.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl)
  phaseC2 := P.phaseC2.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl)
  prob := P.prob
  phaseDeriv t ht := P.phaseDeriv t (Icc_subset_Icc_right h ht)
  derivBound t ht := P.derivBound t (Icc_subset_Icc_right h ht)
  nonneg t ht := P.nonneg t (Icc_subset_Icc_right h ht)
  bounded t ht := P.bounded t (Icc_subset_Icc_right h ht)
  support t ht := P.support t (Icc_subset_Icc_right h ht)
  phaseDeriv2 t ht := P.phaseDeriv2 t (Icc_subset_Icc_right h ht)
  derivBound2 t ht := P.derivBound2 t (Icc_subset_Icc_right h ht)

theorem small_window (ht : 0 < T) :
    ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ s ≤ 1 ∧
      (∫ t in Icc 0 s, (t+s)*P.D₀ t) ≤ 1/16 := by
  have hm : 0 ≤ P.M := le_max_left _ _
  let s := min T (min 1 (1/(32*(P.M+1))))
  have hs : 0 < s := by unfold s; positivity
  have hst : s ≤ T := min_le_left .. 
  have h1 : s ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have h2 : s * (32*(P.M+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨s,hs,hst,h1,?_⟩
  have hi : IntegrableOn P.D₀ (Icc 0 s) :=
    ((sup_integrable ht.le P.cj P.bj).congr_fun
      (fun t h => (P.d_eq t h).symm) measurableSet_Icc).mono_set (Icc_subset_Icc_right hst)
  have hmul : IntegrableOn (fun t => (t+s)*P.D₀ t) (Icc 0 s) :=
    hi.continuousOn_mul (continuousOn_id.add continuousOn_const) isCompact_Icc
  refine (setIntegral_mono_on hmul (integrableOn_const (C := 2*P.M)
    isCompact_Icc.measure_lt_top.ne) measurableSet_Icc ?_).trans ?_
  · intro t h
    have hu := Icc_subset_Icc_right hst h
    rw [P.d_eq _ hu]
    exact mul_le_mul (by linarith [h.2]) (ciSup_le (P.bj _ hu))
      ((norm_nonneg _).trans (le_ciSup (show BddAbove (range fun x => ‖P.J t x‖) from
        ⟨P.M,by rintro _ ⟨x,rfl⟩; exact P.bj _ hu x⟩) 0)) (by norm_num)
  · rw [setIntegral_const,Real.volume_real_Icc_of_le hs.le,smul_eq_mul]
    linarith

theorem has_background (ht : 0 < T) :
    ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : PositiveData s s, B.f = P.f ∧ B.E = selfField P.f := by
  obtain ⟨s,h,l,u,b⟩ := P.small_window ht
  exact ⟨s,h,l,(P.shorten l).positive h le_rfl u b,rfl,rfl⟩
end ClassicalDensity
end
end CoulombR3.Section2.Background

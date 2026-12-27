import CoulombR3.Section2.FanClosure
import CoulombR3.Section1.ProbeProof

/-! The physical fan proposition, on an event uniform in the observation prefix. -/

open Set MeasureTheory
open scoped BigOperators Classical

namespace CoulombR3.Section2
open CoulombR3.Section1

universe u

private theorem fan_dyadic_count_le {N : ℕ} (hN : 3 ≤ N) :
    dyadicScaleCount N gamma0 ≤ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : gamma0 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num [gamma0]
    linarith
  have hnn : 0 ≤ gamma0 * Real.log (N : ℝ) / Real.log 2 :=
    div_nonneg (mul_nonneg gamma0_pos.le (Real.log_nonneg hN1)) hlog2.le
  have hle : gamma0 * Real.log N / Real.log 2 ≤ Real.log N := by
    apply (div_le_iff₀ hlog2).2
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hg (Real.log_nonneg hN1)
  have hf := (Nat.floor_le hnn).trans (hle.trans (Real.log_le_sub_one_of_pos hN0))
  have hfinal : ((⌊gamma0 * Real.log (N : ℝ) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) ≤ N := by
    push_cast
    linarith
  exact_mod_cast hfinal

set_option maxHeartbeats 2000000 in
/-- Proposition p:fan. There is a path-count constant depending only on the
fixed background. At all physical prefixes satisfying the arm and extended
tree bounds, every internally vertex-disjoint family of present paths
has size at most that constant. -/
theorem proposition_2_2_fan_physical (B : ExtendedBackground) :
    ∃ (M₀ : ℕ) (Csep : ℝ), 0 < Csep ∧
      ∀ (A₀ Cstar : ℝ), 0 < A₀ → 0 < Cstar →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
        ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B.toVlasovBackground N Ω),
        ∃ good : Set Ω, MeasurableSet good ∧
          1 - ((N : ℝ) ^ (-(2 : ℝ)) + Real.exp (-((N : ℝ) ^ gamma0)) + Csep / N) ≤ S.P.real good ∧
          ∀ ω ∈ good, ∀ {s : ℝ} {P : GroupSystem N},
          IsPhysicalSystem B.toVlasovBackground S ω s P →
          bulkArmCondition P B.T A₀ ⌊probeLog N⌋₊ Cstar →
          FanExtendedTree (bulkWeight P B.T A₀) (bulkWeight_symm P B.T A₀) ((N : ℝ) ^ (2 : ℝ)) →
          ∀ {m : ℕ} (walk : Fin m → FanWalk N) (i j : Fin N),
          (∀ k, (walk k).vert 0 = i ∧ (walk k).vert (Fin.last (walk k).nEdge) = j) →
          (i = j → ∀ k, 3 ≤ (walk k).nEdge) →
          (∀ k l : Fin m, k ≠ l → ∀ a, (walk k).IsInternal a →
            ∀ b, (walk l).IsInternal b → (walk k).vert a ≠ (walk l).vert b) →
          (∀ k (a : Fin (walk k).nEdge),
            (N : ℝ) ^ (-alpha0) ≤ bulkWeight P B.T A₀
              ((walk k).vert a.castSucc) ((walk k).vert a.succ)) →
          m ≤ M₀ := by
  classical
  have hγ : gamma0 < 1 / 20 := by norm_num [gamma0]
  obtain ⟨Cprobe, hCp, Nprobe, hProbe⟩ := proposition_1_3.{u}
    B.toVlasovBackground (bulkKStar beta0) gamma0 gamma0_pos hγ
  obtain ⟨Csep, hCs, Nsep, hSep⟩ := proposition_bulk_initial_separation.{u} B.toVlasovBackground
  obtain ⟨M₀, hfan⟩ := proposition_2_2_fan_on_bulk_events.{u} B
  refine ⟨M₀, Csep, hCs, fun A₀ Cstar hA₀ hCstar => ?_⟩
  obtain ⟨Nfan, hNfan, hFan⟩ := hfan A₀ Cstar Cprobe hA₀ hCstar hCp
  let N₀ := max Nfan (max Nprobe Nsep)
  refine ⟨N₀, hNfan.trans (le_max_left ..), ?_⟩
  intro N hN Ω _ S
  have : IsProbabilityMeasure S.P := S.hP
  have hN3 : 3 ≤ N := (hNfan.trans (le_max_left .. : Nfan ≤ N₀)).trans hN
  simp only [N₀, max_le_iff] at hN
  obtain ⟨hnf, hnp, hns⟩ := hN
  obtain ⟨test, htMeas, htProb, ht⟩ := hProbe N hnp S (dyadicScaleCount N gamma0)
    (fan_dyadic_count_le hN3) (dyadicScaleList N gamma0)
    (dyadicScale_mem_scaleRange (by omega) gamma0_pos.le)
  obtain ⟨bad, hbMeas, hbProb, hb⟩ := hFan N hnf S
  let sep := {ω | ∃ i j : Fin N, i ≠ j ∧ ‖(S.Z i ω).1 - (S.Z j ω).1‖ < (1 : ℝ) / N}
  have hsMeas : MeasurableSet sep := by
    have he : sep = ⋃ i : Fin N, ⋃ j : Fin N,
        ({_ω : Ω | i ≠ j} ∩ {ω | ‖(S.Z i ω).1 - (S.Z j ω).1‖ < (1 : ℝ) / N}) := by
      ext ω
      simp [sep]
    rw [he]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      (MeasurableSet.const _).inter (measurableSet_lt
        (((measurable_fst.comp (S.hZ_meas i)).sub (measurable_fst.comp (S.hZ_meas j))).norm)
        measurable_const)
  let support := {ω | ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0}
  have hSupMeas : MeasurableSet support := by
    have he : support = ⋂ i : Fin N, {ω | ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0} := by
      ext ω
      simp [support]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((measurable_fst.comp (S.hZ_meas i)).norm.add (measurable_snd.comp (S.hZ_meas i)).norm)
      measurable_const
  have hSupProb : S.P.real supportᶜ = 0 := by
    rw [Measure.real]
    have hh := S.ae_all_mem_support
    rw [ae_iff] at hh
    rw [show S.P supportᶜ = 0 by exact hh, ENNReal.toReal_zero]
  let F := ((bad ∪ testᶜ) ∪ sep) ∪ supportᶜ
  have hF : MeasurableSet F := ((hbMeas.union htMeas.compl).union hsMeas).union hSupMeas.compl
  have htbad : S.P.real testᶜ ≤ Real.exp (-((N : ℝ) ^ gamma0)) := by
    rw [measureReal_compl htMeas, probReal_univ]
    linarith
  have hprob : S.P.real F ≤ (N : ℝ) ^ (-(2 : ℝ)) + Real.exp (-((N : ℝ) ^ gamma0)) + Csep / N := by
    calc
      _ ≤ S.P.real ((bad ∪ testᶜ) ∪ sep) + S.P.real supportᶜ := measureReal_union_le _ _
      _ ≤ (S.P.real (bad ∪ testᶜ) + S.P.real sep) + S.P.real supportᶜ :=
        add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ ((S.P.real bad + S.P.real testᶜ) + S.P.real sep) + S.P.real supportᶜ :=
        add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
      _ ≤ _ := by rw [hSupProb, add_zero]; exact add_le_add (add_le_add hbProb htbad) (hSep N hns S)
  refine ⟨Fᶜ, hF.compl, ?_, ?_⟩
  · rw [measureReal_compl hF, probReal_univ]
    exact sub_le_sub_left hprob 1
  · intro ω hω
    have hh : ω ∉ F := hω
    simp only [F, mem_union, not_or, Set.notMem_compl_iff] at hh
    have hssep : ∀ i j : Fin N, i ≠ j → (1 : ℝ) / N ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖ :=
      fun i j hne => le_of_not_gt fun hlt => hh.1.2 ⟨i, j, hne, hlt⟩
    intro s P
    exact hb ω hh.1.1.1 hh.2 hssep (ht ω hh.1.1.2) (s := s) (P := P)

end CoulombR3.Section2

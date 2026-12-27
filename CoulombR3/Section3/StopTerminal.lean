import CoulombR3.Section3.PlainTheorem
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


/-- The strict range actually delivered by the rank propagation estimate starts at 5K. -/
theorem terminal_five (R : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}
      (F : Finset (Sym2 V)) {M c B : ℝ}, 0 < M → 0 < c → c ≤ 1 → 0 < B →
      ∀ (w : Sym2 V → ℝ), (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → ∀ Kstar : ℕ, 10 ≤ Kstar → 5*Kstar ≤ R →
      ∀ δ : ℝ, 
      (∀ j ≤ R, rankSum F (weightP (G := G) M c B (Real.log N) w wl) j ≤
        N ^ rankThreshold Kstar δ j) →
      ∀ j, 5*Kstar ≤ j → j ≤ R →
      rankSum F (weightP (G := G) M c B (Real.log N) w wl) j <
        N ^ rankThreshold Kstar δ j := by
  obtain ⟨C,η,hCpos,hηpos,uniform⟩ := rank_propagation_uniform.{0,0} R
  filter_upwards [terminal_log_budget hCpos,eventually_ge_atTop (Real.exp 1)] with N hClog hN
  intro V _ G F M c B hM hc hc1 hB w hw m wl hwl Kstar hK hGR δ hZ
  let L := Real.log N
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hN
  have hL1 : 1 ≤ L := by
    dsimp [L]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hN
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let W := weightP (G := G) M c B L w wl
  have hW : ∀ H, 0 ≤ W H := fun H => weightP_nonneg M c B L w wl hwl H
  have hprop := uniform F W hW
  let φ : ℕ → ℝ := fun j => -(rankThreshold Kstar δ j) * L
  have hφ_eq : ∀ j, Kstar ≤ j → φ j = (1 / 20 + rankXi * Real.log ((j : ℝ) / (Kstar : ℝ))) * L := by
    intro j hj
    dsimp [φ]
    rw [rankThreshold_eq_top Kstar (by omega) δ j hj]
    ring
  have hφpos : ∀ j, Kstar ≤ j → j ≤ R → 0 < φ j := by
    intro j hj _
    rw [hφ_eq j hj]
    have hKpos : (0 : ℝ) < (Kstar : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge1 : 1 ≤ (j : ℝ) / (Kstar : ℝ) := (one_le_div hKpos).mpr (by exact_mod_cast hj)
    have hlog : 0 ≤ Real.log ((j : ℝ) / (Kstar : ℝ)) := Real.log_nonneg hge1
    have hξ0 : 0 ≤ rankXi := by unfold rankXi; positivity
    exact mul_pos (by nlinarith) hLpos
  have hφmono : ∀ j k, Kstar ≤ j → j ≤ k → k ≤ R → φ j ≤ φ k := by
    intro j k hj hjk _
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hlt' := rankThreshold_strictAnti_ge Kstar (by omega) δ hj hlt
      dsimp [φ]
      nlinarith
  have hφscale : ∀ j k, Kstar ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ) := by
    intro j k hj hjk _
    rw [hφ_eq j hj, hφ_eq k (le_trans hj hjk)]
    have hKpos : (0 : ℝ) < (Kstar : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKcbrt : 0 < (Kstar : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hKpos _
    have hrew : ∀ n : ℕ, Kstar ≤ n →
        (1 / 20 + rankXi * Real.log ((n : ℝ) / (Kstar : ℝ))) * L / (n : ℝ) ^ (1 / 3 : ℝ) =
        (L / (Kstar : ℝ) ^ (1 / 3 : ℝ)) *
          ((1 / 20 + rankXi * Real.log ((n : ℝ) / (Kstar : ℝ))) /
            ((n : ℝ) / (Kstar : ℝ)) ^ (1 / 3 : ℝ)) := by
      intro n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [Real.div_rpow hn0 hKpos.le]
      field_simp [hKcbrt.ne']
    rw [hrew j hj, hrew k (le_trans hj hjk)]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hLpos.le hKcbrt.le)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) / (Kstar : ℝ) := (one_le_div hKpos).mpr (by exact_mod_cast hj)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) / (Kstar : ℝ) :=
      (one_le_div hKpos).mpr (by exact_mod_cast le_trans hj hjk)
    have hle : (j : ℝ) / (Kstar : ℝ) ≤ (k : ℝ) / (Kstar : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hjk) hKpos.le
    exact rankProfile_antitoneOn hj1 hk1 hle
  have hφK : C * Real.log (2 + L) ≤ φ Kstar := by
    have : φ Kstar = L / 20 := by
      dsimp [φ]; rw [rankThreshold_at_Kstar Kstar (by omega) δ]; ring
    rw [this]; exact hClog
  have hbase : ∀ j, Kstar ≤ j → j < 5 * Kstar → rankSum F W j ≤ Real.exp (-φ j) := by
    intro j _ hj5
    have hleR : j ≤ R := by omega
    have h1 := hZ j hleR
    have hexp : Real.exp (-φ j) = N ^ (rankThreshold Kstar δ j) := by
      dsimp [φ, L]
      rw [Real.rpow_def_of_pos hNpos]
      congr 1; ring
    rwa [hexp]
  have hlam0_ge : 1 / L ≤ 1 / (c ^ 2 * L) := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have h1 : c ^ 2 * L ≤ L := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) h1
  have hres := hprop Kstar (by omega) (by omega) L (1 / (c ^ 2 * L)) hL1 (by positivity)
    (weightP_satisfiesExactCover hM hc.ne' hB.ne' hLpos w hw wl hwl)
    (Or.inl hlam0_ge) φ hφpos hφmono hφscale hφK hbase
  intro j hj5K hjR
  have hbound := hres j hj5K hjR
  have hφj_pos : 0 < φ j := hφpos j (by omega) hjR
  have hstrict : Real.exp (-(1 + η) * φ j) < Real.exp (-φ j) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hexp : Real.exp (-φ j) = N ^ (rankThreshold Kstar δ j) := by
    dsimp [φ, L]
    rw [Real.rpow_def_of_pos hNpos]
    congr 1; ring
  exact lt_of_le_of_lt hbound (hexp ▸ hstrict)



end
end CoulombR3.Section3.Stop

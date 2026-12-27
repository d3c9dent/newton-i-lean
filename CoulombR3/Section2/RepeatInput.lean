import CoulombR3.Section2.RepeatScales
open MeasureTheory Set Filter
namespace CoulombR3.Section2.Repeat
open CoulombR3.Section1
noncomputable section

variable {n : ℕ} {P : GroupSystem n} (e : LocalEdge P)
    {s A H : ℝ} {p : LocalTestParams}

theorem z_le (h : 1 ≤ P.N) (p : LocalTestParams) : z p P.N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos h (by linarith [p.chi_pos])

theorem weak (B : ExtendedBackground) (h0 : P.t₀ = 0) (hs : s ≤ P.t₁)
    (ht : P.t₁ ≤ B.T) (sc : Scales p A H P.N)
    (h : (e.dStar B.Tbar).real univ ≤ P.N ^ (-p.a / 2)) :
    Diffuse P.N s (z p P.N) (b P.N) (radius e) := by
  have h1 : 1 ≤ P.N := by linarith [sc.three]
  have hm := (mass_weak e h0 B.hTbar).trans h
  refine ⟨(cutoff e h0 hs (ht.trans B.hT_le_one) (show 0 < cut p P.N from
    Real.rpow_pos_of_pos P.hN _)).trans ((add_le_add (mul_le_mul_of_nonneg_left hm
      (Real.rpow_pos_of_pos P.hN _).le) le_rfl).trans sc.small),?_,Or.inl
        ((mass_mono e h0 (Icc_subset_Icc_right hs)).trans (hm.trans sc.weak))⟩
  intro D _ sub
  refine (mass_mono e h0 (sub.trans (Icc_subset_Icc_right hs))).trans
    (hm.trans (sc.weak.trans ((z_le h1 p).trans ?_)))
  unfold b
  rw [← Real.rpow_neg P.hN.le]
  exact Real.one_le_rpow h1 (by norm_num)

set_option maxHeartbeats 1000000 in
theorem recent_input (B : ExtendedBackground) (h0 : P.t₀ = 0) (hs : s ≤ P.t₁)
    (ht : P.t₁ ≤ B.T) (sc : Scales p A H P.N) (ha : 0 < A) (hh : 0 < H)
    (tr : P.I_int e.left e.right (Icc 0 P.t₁) ≤ H *
      Real.sqrt (A * Real.log P.N * P.totalWeight e.left e.right B.T A / P.N))
    (hw : (e.omega B.T B.Tbar A).real univ ≤ P.N ^ (4*p.sigma))
    (ho : e.outsideMass B.T B.Tbar A ≤ P.N ^ (-(1/1000:ℝ))) :
    Diffuse P.N s (z p P.N) (b P.N) (radius e) := by
  have hr := regular e h0 le_rfl
  have hl := Real.log_pos (show 1 < P.N by linarith [sc.three])
  have hmul := (mul_pos ha hl).le
  have hw' := hw
  rw [LocalEdge.omega,P.pulseWeightMeasure_real_univ e.left e.right h0 e.property.2 hr.pos B.hT
    B.hTbar ha sc.three ht] at hw'
  refine ⟨(impulse_le e h0 hs).trans (tr.trans (le_trans ?_ sc.trace)),?_,Or.inr ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hmul) P.hN.le)) hh.le
  · intro D _ sub
    exact (mass_weight e h0 ha B.hT sc.three (Tbar := B.Tbar) MeasurableSet.univ
      (sub.trans (Icc_subset_Icc_right hs)) (subset_univ _)).trans
        ((mul_le_mul_of_nonneg_left hw hmul).trans sc.total)
  · unfold LocalEdge.outsideMass at ho
    have hp := Real.rpow_pos_of_pos P.hN (-(1/1000:ℝ))
    obtain ⟨_,⟨τ,hτ,rfl⟩,hτ'⟩ := exists_lt_of_csInf_lt
      ((nonempty_Icc.mpr (show -B.Tbar ≤ B.T by linarith [B.hTbar,B.hT])).image _)
      (ho.trans_lt (show P.N ^ (-(1/1000:ℝ)) < 2 * P.N ^ (-(1/1000:ℝ)) by linarith))
    refine ⟨τ,_,(Real.rpow_pos_of_pos P.hN _).le,sc.width,?_,?_⟩
    · intro t h
      rw [abs_le]
      constructor <;> linarith [h.1,h.2,hτ.1,hτ.2,B.hT_le_one,B.hTbar_le]
    · refine le_trans (mass_weight e h0 ha B.hT sc.three (Tbar := B.Tbar)
        (E := {t | P.N ^ (-(3/100:ℝ)) < |t-τ|}) (measurableSet_lt measurable_const (by fun_prop))
        (sdiff_subset.trans (Icc_subset_Icc_right hs)) (fun t h => show P.N ^ (-(3/100:ℝ)) < |t-τ| from lt_of_not_ge h.2))
        ((mul_le_mul_of_nonneg_left hτ'.le hmul).trans sc.tail)

def peak (F : PulseProfile P e.left e.right) (hs : s ≤ P.t₁)
    {c C : ℝ} (hc : F.c = c) (hF : P.N ^ (-(1/3:ℝ)) ≤ F.Q)
    (hθ : pulseTheta P.N F.p F.Q ≤ C) (hC : 2 / c^2 ≤ C) :
    Peak P.N s c C (radius e) where
  p := F.p
  τ := F.tau
  Q := F.Q
  θ := pulseTheta P.N F.p F.Q
  hp := F.p_pos
  hQ := F.hQ
  floor := hF
  nonneg := by unfold pulseTheta; positivity [F.p_pos,F.hQ,P.hN]
  cap := hθ
  radial := fun t h => by rw [← hc]; exact (F.hr t (Icc_subset_Icc_right hs h)).1
  bound := by
    refine (impulse_le e F.h0 hs).trans (F.impulse_moment.1.trans ?_)
    rw [hc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (by unfold pulseTheta; positivity [F.p_pos,F.hQ,P.hN])) F.hQ.le
end
end CoulombR3.Section2.Repeat

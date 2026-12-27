import CoulombR3.Section3.RestoreMass
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

theorem controls (B : ExtendedBackground) (p : LocalTestParams)
    {β γ C A c : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hC : 0 < C) (hc : 0 < c) (ha : 0 < A) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {P Q : GroupSystem n} (T : Twin P Q),
      Prefix B p β γ C A c P → Prefix B p β γ C A c Q →
        ∀ e, Slow T e p.nu → Control T e p.nu L := by
  obtain ⟨U,u⟩ := Pins.Calibration.exists_available B β
  obtain ⟨D,d,_,_,cal⟩ := Pins.calibrated U u p hβ hβγ hγ hC ha hc
  obtain ⟨L,hl,m⟩ := pair_mass B p hβ hβγ hγ hC hc ha
  obtain ⟨K,hk,r⟩ := lemma_2_4_repeat_physical B p hβ hβγ hγ hC hc
    (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨n₀,rr⟩ := r A ha
  have small : ∀ᶠ n : ℕ in atTop, U.Cq * scale p.nu n < 1 := by
    have ex : 0 < 1/3-p.nu := by
      have a := p.hlam_lt
      norm_num at a
      linarith [p.hnu_lt]
    have lim := ((tendsto_rpow_neg_atTop ex).comp tendsto_natCast_atTop_atTop).const_mul U.Cq
    rw [mul_zero] at lim
    unfold scale
    rw [show -(1/3:ℝ)+p.nu = -(1/3-p.nu) by ring]
    exact lim.eventually (gt_mem_nhds zero_lt_one)
  have hq := U.hq
  refine ⟨U.Cq + L + K,by linarith,?_⟩
  filter_upwards [cal,m,eventually_ge_atTop n₀,small] with n hlaw hm h₀ hs P Q T hp hq' e h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨X,eq,_⟩ := hlaw P hp
    have v := h.l
    unfold scale at v
    rw [← T.l.size] at v
    obtain ⟨F,eqf,_⟩ := (X.fusion _ v).2.2.2.2.1
    rw [eq] at eqf
    obtain ⟨q,_,_,q',_⟩ := U.peak_fits eqf
    have pos := zero_lt_one.trans_le hq
    intro t ht
    have qt := (F.hq t (PinMoment.left ht)).2
    rw [q,q'] at qt
    have lt := qt.trans (mul_le_mul_of_nonneg_left h.l pos.le)
    unfold GroupSystem.qScale at lt
    have min := (min_le_iff.mp lt).resolve_left hs.not_ge
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith : U.Cq ≤ U.Cq+L+K)
      (by unfold scale; positivity : 0 ≤ scale p.nu n))
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))).trans min
  · apply (mass_real T e (C:=L * amp p.nu n) (by unfold amp; positivity)
      (hm P Q hp hq' _ _ h.l h.r)).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (by unfold amp; positivity)
  · obtain ⟨_,_,cost⟩ := rr n h₀ P Q hp hq'
    obtain ⟨l,r⟩ := same_edge T.size T.l.one T.r.one h.ne
    exact moment_real T e ((cost _ _ l r).1.trans (by linarith))

end
end CoulombR3.Section3.Restoration

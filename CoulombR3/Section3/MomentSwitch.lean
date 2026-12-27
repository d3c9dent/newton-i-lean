import CoulombR3.Section3.MomentShared
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


def dMin (u : Calibration) := min ((8 * u.C ^ 3)⁻¹) ((4 * u.C ^ 2 * u.Cq)⁻¹)
def Gate (u : Calibration) (p : LocalTestParams) (n : ℕ) :=
  1 < dMin u * (n:ℝ)^(3*p.nu - 2*p.chi)

theorem gate (u : Calibration) (p : LocalTestParams) :
    ∀ᶠ n : ℕ in atTop, Gate u p n := by
  have z := u.hC
  have hq := zero_lt_one.trans_le u.hq
  have hp : 0 < dMin u := lt_min (by positivity) (by positivity)
  have ex : 0 < 3*p.nu - 2*p.chi := by
    unfold LocalTestParams.chi; linarith [p.hnu_pos]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop ex).eventually (eventually_gt_atTop (1/dMin u)))] with n h
  exact (div_lt_iff₀' hp).mp h

theorem matched_dstar (_L : Lane P B u p A d M) (h : matched B u p e) (v : fast p e) :
    dMin u * P.N^(3*p.nu - 2*p.chi) ≤ (e.dStar B.Tbar).real univ := by
  obtain ⟨F,z,θ⟩ := Lane.has_peak e h
  obtain ⟨q,_,c,cq,_⟩ := u.peak_fits z
  have m := (F.DStar_mass B.hTbar).1
  rw [c,cq] at m
  refine le_trans ?_ m
  have np := P.hN
  have hq := F.hQ
  have hp := F.p_pos
  have y := zero_lt_one.trans_le u.hq
  have y' := u.hC
  have t : 0 ≤ dMin u := le_min (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ t
  have d : F.Dscale = P.N * F.Q^3 * pulseTheta P.N F.p F.Q ^ 2 := by
    unfold PulseProfile.Dscale pulseTheta; field_simp
  rw [d]
  have f := v.trans_eq q.symm
  calc
    _ = P.N * (P.N^(-(1/3:ℝ)+p.nu))^3 * (P.N^(-p.chi))^2 := by
      rw [← Real.rpow_mul_natCast np.le,←Real.rpow_mul_natCast np.le,
        mul_comm P.N,← Real.rpow_add_one np.ne',←Real.rpow_add np]
      push_cast; ring_nf
    _ ≤ _ := by gcongr

namespace Lane
variable (L : Lane P B u p A d M) {x : ℝ}

def Relaxed (e : LocalEdge P) (x : ℝ) :=
  L.Allowed e x ∨ x ∈ domain B e ∧ (e.dStar B.Tbar).real univ ≤ P.N^(-p.a/2)

lemma relaxed_off (hx : L.Relaxed e x) (h : ¬matched B u p e) :
    first e (Icc 0 P.t₁) (pin x) ≤ threshold p P.N := by
  rcases hx with m|⟨g,a⟩
  · exact L.off m h
  have t := first_bound e L.table.h0 measurableSet_Icc (Subset.refl _) (b:=1)
    (fun _ v => unit L.table v (valid_pin L.table g))
  rw [one_mul] at t
  exact t.trans ((amount_weak L.table e (Subset.refl _)).trans (a.trans L.enough.weak))

lemma relaxed_on (gate : Gate u p n) (hx : L.Relaxed e x)
    (h : matched B u p e) (v : fast p e) : L.Allowed e x := by
  rcases hx with m|⟨_,a⟩
  · exact m
  have z := matched_dstar L h v
  have q := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [L.table.large] : 1 ≤ P.N) (by linarith [p.a_pos] : -p.a/2 ≤ 0)
  have t := z.trans (a.trans q)
  rw [L.table.size] at t
  exact (not_lt_of_ge t gate).elim
end Lane

end
end CoulombR3.Section3.PinMoment

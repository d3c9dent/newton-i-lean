import CoulombR3.Section3.MomentInfo
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}

namespace Lane
variable (L : Lane P B u p A d M) {x : ℝ} {E : Set ℝ}
include L

lemma off (hx : L.Allowed e x) (h : ¬ matched B u p e) :
    first e (Icc 0 P.t₁) (pin x) ≤ threshold p P.N := by
  have absbd := first_bound e L.table.h0 measurableSet_Icc (Subset.refl _) (b:=1)
    (fun _ v => unit L.table v (valid_pin L.table hx.1))
  rw [one_mul] at absbd
  by_cases iso : e.IsolatedAtSpeed B.toVlasovBackground u.ε
  · by_cases large : P.N^(-1/10:ℝ) ≤ Pins.weight B A e
    · obtain ⟨F,hf⟩ := (L.table.peak e).mpr iso
      have m := band_pin hf (hx.2.1 ⟨iso,large⟩)
      have b := peak_first e F (Real.rpow_nonneg P.hN.le _) m
      rw [(u.peak_fits hf).2.1,← peak_angle hf] at b
      exact b.trans ((mul_le_mul_of_nonneg_left (le_of_not_ge h)
        (by positivity [P.hN,u.hc])).trans L.enough.peak)
    have nn := mul_nonneg L.table.pos.le (log_pos_of_three_le L.table.large).le
    exact absbd.trans ((amount_bound L.table e (Subset.refl _)).trans
      ((mul_le_mul_of_nonneg_left (le_of_not_ge large) nn).trans L.enough.small))
  rcases (L.tests.classification e).resolve_left iso with small|near
  · exact absbd.trans ((amount_weak L.table e (Subset.refl _)).trans (small.trans L.enough.weak))
  by_cases a : (e.dStar B.Tbar).real univ ≤ P.N^(-p.a/2)
  · exact absbd.trans ((amount_weak L.table e (Subset.refl _)).trans (a.trans L.enough.weak))
  have late : Pins.recent B u L.base e := ⟨iso,by rw [L.scale]; exact lt_of_not_ge a⟩
  exact (recent_first L.table near.1 late hx.1 (hx.2.2.1 late)).trans L.enough.late

lemma on (hm : 1 ≤ M) (hx : L.Allowed e x) (h : matched B u p e) :
    first e (Icc 0 P.t₁) (pin x) ≤ constant u M := by
  obtain ⟨F,hf,_⟩ := has_peak e h
  have m := peak_first e F (zero_le_one.trans hm) (band_pin hf (hx.2.2.2 h))
  obtain ⟨_,c,_,_,θ,_⟩ := u.peak_fits hf
  rw [c] at m
  exact m.trans (mul_le_mul_of_nonneg_left θ (by positivity [u.hc,show 0 < M by linarith]))

lemma matching : IsMatching LocalEdge.Adj {e : LocalEdge P | matched B u p e} := by
  have m := L.tests.angular_matching
  rw [L.shared] at m
  exact fun e he f hf => m e (has_peak e he) f (has_peak f hf)

lemma angle (hx : L.Allowed e x) (h : matched B u p e) (sc : fast p e) :
    ∃ F : PulseProfile P e.left e.right, u.peak B e = some F ∧
      |pin x-F.tau| ≤ hν p P.N/16 ∧ F.h ≤ P.N^(-3*p.nu+p.chi) ∧
      (∑ f ∈ e.neighbors, f.localD ({t | |t - F.tau| ≤ hν p P.N/4} ∩
        Icc (-B.Tbar) B.T)) ≤ P.N^(-10*p.chi) := by
  obtain ⟨F,hf,a⟩ := has_peak e h
  obtain ⟨w,z⟩ := L.tests.angular_window e F (by rw [L.shared]; exact hf) a sc
  have m : 0 ≤ M := by
    have r := (band_pin hf (hx.2.2.2 h))
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans r) F.h_pos
  exact ⟨F,hf,(band_pin hf (hx.2.2.2 h)).trans
    ((mul_le_mul_of_nonneg_left w m).trans L.enough.near),w,z⟩

lemma tail (hx : L.Allowed e x) (h : matched B u p e) (sc : fast p e)
    (me : MeasurableSet E) (sub : E ⊆ Icc 0 P.t₁)
    (far : ∀ t ∈ E, hν p P.N/8 < |t-pin x|) :
    first e E (pin x) ≤ hν p P.N/4 := by
  obtain ⟨F,hf,near,w,_⟩ := L.angle hx h sc
  have hp : 0 < hν p P.N := Real.rpow_pos_of_pos P.hN _
  have z := peak_outer e F (by positivity) near me sub (fun v hv => by linarith [far v hv])
  obtain ⟨_,c,_,_,θ,_⟩ := u.peak_fits hf
  have nt : 0 ≤ pulseTheta P.N F.p F.Q := by unfold pulseTheta; positivity [P.hN,F.p_pos,F.hQ]
  rw [c] at z
  refine z.trans (le_trans ?_ L.enough.tail)
  gcongr
  all_goals positivity [u.ht,u.hc,F.h_pos]
end Lane

end
end CoulombR3.Section3.PinMoment

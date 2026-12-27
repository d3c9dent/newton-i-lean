import CoulombR3.Section3.MomentPeak
import CoulombR3.Section3.MomentBudget
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


/-- One column of the actual listed local tests, using the common exclusions
from the last slot. -/
structure Lane (P : GroupSystem n) (B : ExtendedBackground) (u : Calibration)
    (p : LocalTestParams) (A d M : ℝ) where
  base : LocalTestParams
  scale : base.a = p.a
  table : Timetable P B u base A d M
  enough : Budget p u A d M P.N
  D : ℝ
  low : ℝ
  tests : PhysicalLocalConclusion P B p A u.ε D low
  shared : tests.profile = u.peak B
  large : ∀ e : LocalEdge P, P.N^(-p.chi) ≤ u.angle B e → P.N^(-1/10:ℝ) ≤ Pins.weight B A e

def matched (B : ExtendedBackground) (u : Calibration) (p : LocalTestParams) (e : LocalEdge P) :=
  P.N^(-p.chi) ≤ u.angle B e

def fast (p : LocalTestParams) (e : LocalEdge P) :=
  P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale

def window (p : LocalTestParams) (N s x : ℝ) :=
  Icc (0:ℝ) s ∩ {t | |t-x| ≤ hν p N / 8}

lemma window_meas (p : LocalTestParams) (N s x : ℝ) : MeasurableSet (window p N s x) :=
  measurableSet_Icc.inter (measurableSet_le (by fun_prop) measurable_const)

lemma peak_angle {F : PulseProfile P e.left e.right} (h : u.peak B e = some F) :
    u.angle B e = pulseTheta P.N F.p F.Q := by
  simp only [Calibration.angle,Calibration.radiusAt,h,Option.elim_some,(u.peak_fits h).1]

lemma band_pin {F : PulseProfile P e.left e.right} (h : u.peak B e = some F)
    {x R : ℝ} (hx : x ∈ centralBand B u e R) : |pin x-F.tau| ≤ R*F.h := by
  apply (projected x F.tau F.htau.1).trans
  simpa only [centralBand,mem_ofPred_eq,Calibration.width,Calibration.centre,h,Option.elim_some] using hx

lemma median_band {q : LocalTestParams} (t : Timetable P B u q A d M) (hc : centred B u A e) :
    middle B A e ∈ centralBand B u e M := by
  have s := t.tail e hc
  rw [band_bad] at s
  have z := (t.law e).central (s.trans_lt (by
    unfold Pins.weight
    linarith [(t.law e).pos])) (middle_mem t e).2.2
  change |middle B A e-u.centre B e| ≤ M * u.width B e
  rw [abs_le]
  change _ ≤ middle B A e ∧ middle B A e ≤ _ at z
  constructor <;> linarith [z.1,z.2]

namespace Lane
variable (L : Lane P B u p A d M)

def Allowed (e : LocalEdge P) (x : ℝ) :=
  x ∈ domain B e ∧
  (centred B u A e → x ∈ centralBand B u e (P.N^d)) ∧
  (Pins.recent B u L.base e → x ∈ recentBand B A e) ∧
  (matched B u p e → x ∈ centralBand B u e M)

include L

omit L in
lemma has_peak (e : LocalEdge P) (h : matched B u p e) :
    ∃ F, u.peak B e = some F ∧ P.N^(-p.chi) ≤ pulseTheta P.N F.p F.Q := by
  unfold matched at h
  cases z : u.peak B e with
  | none =>
    simp [Calibration.angle,Calibration.radiusAt,z,pulseTheta] at h
    exact False.elim ((not_le.mpr (Real.rpow_pos_of_pos P.hN (-p.chi))) h)
  | some F => exact ⟨F,rfl,h.trans_eq (peak_angle z)⟩

lemma centre_of_match (h : matched B u p e) : centred B u A e := by
  obtain ⟨F,hf,_⟩ := has_peak e h
  exact ⟨(L.table.peak e).mp ⟨F,hf⟩,L.large e h⟩

lemma allowed {x : ℝ} {pr : Prop} (ok : x ∉ exceptions B u L.base A d e)
    (on : enforced B u A e p.nu pr → x ∈ centralBand B u e M) : L.Allowed e x := by
  obtain ⟨a,_,b,c⟩ := accepted B u L.base A d e ok
  exact ⟨a,b,c,fun h => on ⟨L.centre_of_match h,.inr (.inr h)⟩⟩

lemma allowed_median (e : LocalEdge P) : L.Allowed e (middle B A e) := by
  refine ⟨(middle_mem L.table e).1,?_,fun h =>
    (L.table.span e h).2.2 (middle_mem L.table e).2.2,
    fun h => median_band L.table (L.centre_of_match h)⟩
  intro h
  have z := median_band L.table h
  obtain ⟨F,a⟩ := (L.table.peak e).mpr h.1
  have w : 0 ≤ u.width B e := by simpa [Calibration.width,a] using F.h_pos.le
  exact le_trans (show |middle B A e - u.centre B e| ≤ M * u.width B e from z)
    (mul_le_mul_of_nonneg_right L.enough.enough w)

end Lane

end
end CoulombR3.Section3.PinMoment

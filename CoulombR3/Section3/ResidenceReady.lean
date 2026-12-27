import CoulombR3.Section3.ResidenceBase
import CoulombR3.Section3.ResidenceHeight
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

variable {F : PulseProfile P e.left e.right}

def ordinary (B : ExtendedBackground) (A μ : ℝ) (e : LocalEdge P) :=
  Section3.weight B A e ≤ P.N^μ

structure Room (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A μ : ℝ) (n : ℕ) : Prop where
  basic : ∀ P : GroupSystem n, r.Prefixes B A P → Facts r B U A P
  small : ∀ P : GroupSystem n, r.Prefixes B A P → SmallFor P U B A (iota₀/2)
  low : NearAngle.Height r B U A (μ/2) n
  logA : A*Real.log n ≤ (n:ℝ)^(μ/2)
  logB : (bulkTraceConst B.toVlasovBackground r.β*A)*Real.log n ≤ (n:ℝ)^(μ/2)
  logH : heightC B U A*Real.log n ≤ (n:ℝ)^(iota₀/2)
  enough : rawC B r * base μ n ≤ reserve μ n
  high : 4 ≤ (n:ℝ)^(2*iota₀)
  light : 4 ≤ (n:ℝ)^(1/6-3*μ/4)
  n3 : 3 ≤ n

lemma room (cl : r.Clocks B U bM) (ap : 0 < A) (mp : 0 < μ) (ms : μ ≤ mu₀) :
    ∀ᶠ n : ℕ in atTop, Room r B U A μ n := by
  have i : 0 < iota₀/2 := by norm_num [iota₀]
  have u : 0 < 1/6-3*μ/4 := by unfold mu₀ at ms;linarith
  filter_upwards [facts cl ap,small_for r B U ap i,NearAngle.height r B U ap (half_pos mp),
    ignore_log mp ap.le,ignore_log mp (mul_nonneg (bulkTraceConst_pos B.toVlasovBackground r.β).le ap.le),
    ignore_log (show 0 < iota₀ by norm_num [iota₀]) (heightC_pos B U ap).le,
    ample mp (rawC B r),
    ((tendsto_rpow_atTop (show 0 < 2*iota₀ by norm_num [iota₀])).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4),
    ((tendsto_rpow_atTop u).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4),eventually_ge_atTop 3]
    with n a b c d e f g j k l
  exact ⟨a,b,c,d,e,f,g,j,k,l⟩

variable (l : Room r B U A μ n) (h : Facts r B U A P)
include h
lemma Facts.pq (e : LocalEdge P) : 0 < e.initialScale :=
  P.qScale_pos_of_r_pos (h.sep e 0 h.start)

include l
lemma Room.beginning (he : ordinary B A μ e) :
    reserve μ P.N ≤ P.r e.left e.right 0 * e.initialScale := by
  have z := l.logA
  rw [← (physical h.pr.first).size] at z
  refine reward P.hN (h.sep e 0 h.start) (h.pq e) ((h.initial e).trans ?_)
  rw [Real.rpow_add P.hN]
  exact mul_le_mul z he (by rw [←omega_weight h.pr.first h.hn h.ap]; exact measureReal_nonneg) (by positivity [P.hN])

lemma Room.radial (he : ordinary B A μ e) (m : U.peak B e = some F) :
    reserve μ P.N ≤ F.p * e.initialScale := by
  refine reward P.hN F.p_pos (h.pq e) ((h.angle_lower m l.low).trans ?_)
  rw [Real.rpow_add P.hN]
  exact mul_le_mul_of_nonneg_left he (by positivity [P.hN])

lemma Room.radius (he : ordinary B A μ e) (ht : t ∈ Icc 0 P.t₁) :
    reserve μ P.N ≤ P.r e.left e.right t := by
  have z := l.logB
  rw [← (physical h.pr.first).size] at z
  have nn : 0 ≤ Section3.weight B A e := by
    rw [←omega_weight h.pr.first h.hn h.ap]
    exact measureReal_nonneg
  refine trace_reward P.hN (h.sep e t ht) ((h.trace e.left e.right e.property.2.2 t ht).trans ?_)
  rw [Real.rpow_add P.hN]
  have f := mul_le_mul_of_nonneg_left (mul_le_mul z he nn (by positivity [P.hN])) P.hN.le
  unfold Section3.weight at f
  exact le_trans (by ring_nf; exact le_rfl) f

lemma Room.speed (he : ordinary B A μ e) :
    base μ P.N ≤ e.initialScale^2 := by
  have u := l.enough
  rw [← (physical h.pr.first).size] at u
  have b := h.raw_le (i:=e.left) (j:=e.right) e.property.2.2 h.start
  have c := (le_add_of_nonneg_right (norm_nonneg _)).trans b
  have d := (u.trans (l.beginning h he)).trans (mul_le_mul_of_nonneg_right c (h.pq e).le)
  rw [mul_assoc] at d
  rw [sq]
  exact (mul_le_mul_iff_right₀ (zero_lt_one.trans_le (rawC_one B r))).mp d

end Residence

end
end CoulombR3.Section3.TwoChords

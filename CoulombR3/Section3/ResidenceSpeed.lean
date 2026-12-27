import CoulombR3.Section3.ResidenceTest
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

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

variable {F : PulseProfile P e.left e.right}

open Anchor
variable (ok : Room r B U A μ n) (h : Facts r B U A P)

open VelocityTest Reduction
variable {b₀ η : ℝ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I D : Full n}
    {S : Set (Fin n)} {o : Option (LocalEdge P)}

variable {D₀ : ℝ}

variable (buf : Buffer U K μ n) (light : ordinary B A μ e)
    (iso : Isolated U B e)

lemma scale_pair (m : U.peak B e = some F)
    (w : name e = s(i,j)) (ht : t ∈ Icc 0 P.t₁) :
    e.initialScale/U.Cq ≤ P.qScale i j t ∧ P.qScale i j t ≤ U.Cq*e.initialScale := by
  obtain ⟨eq,_,_,c,_⟩ := U.peak_fits m
  have a := F.hq t ht
  rw [eq,c] at a
  rcases same_at w with ⟨v,b⟩|⟨v,b⟩ <;> rw [v,b] at a
  · exact a
  rwa [P.qScale_symm] at a

structure Aligned (U : Pins.Calibration) (K : ℝ) (e : LocalEdge P) (q : ℝ) : Prop where
  qp : 0 < q
  left : q ≤ Gain U K * e.initialScale
  right : e.initialScale ≤ Gain U K * q

include ok buf h iso light in
lemma aligned (z : Test P e.left e.right K p q) :
    Aligned U K e q ∧ base μ P.N ≤ p*q := by
  obtain ⟨F,a⟩ := h.fits e iso
  obtain ⟨t,ht,sp,vq,rq⟩ := z.time
  have cp := zero_lt_one.trans_le U.hq
  have kp := zero_lt_one.trans_le buf.first
  have pq := h.pq e
  have q₀ := h.lower e.left e.right e.property.2.2 0 h.start
  have m := ok.radial h light a
  have rad := scale_pair a (show name e = s(e.left,e.right) from rfl) ht
  have v := (U.peak_fits a).2.2.2.2.2.2 t ht
  have b := buf.cover
  have d := buf.room
  rw [← (physical h.pr.first).size] at b d
  have u := h.sep e t ht
  have t₀ := strong_at P.hN u cp q₀
    (m.trans (mul_le_mul_of_nonneg_right v pq.le)) b rad.1
  have ph := strong P.hN u (P.qScale_pos_of_r_pos u) t₀ (min_le_right ..)
  have x : e.initialScale ≤ Gain U K * q := by
    have g := (div_le_iff₀ cp).mp
      (rad.1.trans (ph.trans (mul_le_mul_of_nonneg_left rq (by norm_num))))
    unfold Gain; exact g.trans_eq (by ring)
  have y : q ≤ Gain U K * e.initialScale := by
    apply (vq.trans (mul_le_mul_of_nonneg_left rad.2 kp.le)).trans
    unfold Gain
    nlinarith only [mul_pos (mul_pos cp kp) pq]
  refine ⟨⟨z.speed,y,x⟩,?_⟩
  have g := mul_le_mul (v.trans sp) x pq.le (mul_pos kp z.positive).le
  have g₁ : 0 < Gain U K := by unfold Gain;positivity
  apply (mul_le_mul_iff_right₀ (mul_pos kp g₁)).mp
  exact ((d.trans m).trans g).trans_eq (by ring)

lemma gain_two (U : Pins.Calibration) (k : 1 ≤ K) : 2 ≤ Gain U K :=
  le_trans (by norm_num : (2:ℝ) ≤ 2*1*1) (mul_le_mul
    (mul_le_mul_of_nonneg_left U.hq (by norm_num)) k zero_le_one (by positivity [U.hq]))

lemma hinge_aligned (k : 1 ≤ K) (qp : 0 < Q) (a : e.initialScale ≤ Q)
    (b : Q ≤ 2*e.initialScale) : Aligned U K e Q := by
  have l := gain_two U k
  refine ⟨qp,b.trans (mul_le_mul_of_nonneg_right l (by linarith)),?_⟩
  exact a.trans (le_mul_of_one_le_left qp.le (by linarith))

end Residence

end
end CoulombR3.Section3.TwoChords

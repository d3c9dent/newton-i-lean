import CoulombR3.Section3.MarkedChoose
import CoulombR3.Section3.MarkedTree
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
open Spread VelocityTest Anchor Reduction Coordinates


variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

variable {z z' : PhasePoint} {a₀ b₀ bM W' J₁ d' η : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {o : Option (LocalEdge P)}
    {w₀ : ℝ≥0∞} {j₀ : RoughPin}
open Residence
namespace Paper

lemma wide_price (hp : 0 < p) (hq : 0 < q) (hH : 0 ≤ H)
    (pn : 1 ≤ N) (mp : 0 ≤ μ) (l : Residence.base μ N ≤ p) :
    H/(p^3*q) ≤ (N^(12*μ)*H)/((max p (thick μ N))^3*q) := by
  have n₀ := zero_lt_one.trans_le pn
  have t := Real.one_le_rpow pn (show 0 ≤ 4*μ by positivity)
  have z : thick μ N = N^(4*μ) * Residence.base μ N := by
    unfold thick Residence.base
    rw [←Real.rpow_add n₀]
    congr 1;ring
  have a := max_le (le_mul_of_one_le_left hp.le t)
    (z.trans_le (mul_le_mul_of_nonneg_left l (by linarith)))
  have s : 0 < max p (thick μ N) := lt_max_of_lt_left hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.le a 3) hq.le) hH) ?_
  rw [mul_pow,← Real.rpow_mul_natCast n₀.le,
    show 4*μ*↑(3:ℕ) = 12*μ by push_cast;ring]
  exact le_of_eq (by ring)

lemma expanded (l : Point N R H p q (t,z) w₀)
    (x : Residence.Test P i j K p q) (pn : 1 ≤ N) (mp : 0 ≤ μ)
    (sm : thick μ N ≤ N^(-(1/3:ℝ))) (g : Residence.base μ N ≤ p)
    (c : ‖z'-z‖ ≤ 2*thick μ N)
    (hH : 0 ≤ H) (r : 1 ≤ R) (k : R+6 ≤ K) :
    Stamp P i j N R (N^(12*μ)*H) K (max p (thick μ N)) q z' w₀ := by
  have a := x.positive
  have b := x.speed
  have s := sm.trans l.low
  have kp : 1 ≤ K := by linarith
  have m : p ≤ max p (thick μ N) := le_max_left ..
  have f : thick μ N ≤ max p (thick μ N) := le_max_right ..
  have d := a.trans_le m
  obtain ⟨y,j₁⟩ := Lag.box_mem.mp l.box
  have w := (norm_le_norm_sub_add z'.1 z.1).trans (add_le_add ((norm_fst_le _).trans c) y)
  have w' := (norm_le_norm_sub_add z'.2 z.2).trans (add_le_add ((norm_snd_le _).trans c) j₁)
  refine ⟨⟨d,b,x.above,?_⟩,⟨l.pos.1.trans m,max_le l.pos.2 (s.trans l.vel.2)⟩,l.vel,
    l.low,l.cap,max_le (l.order.trans ?_) (s.trans (le_mul_of_one_le_left b.le kp)),
    Lag.box_mem.mpr ⟨?_,?_⟩,
    l.bound.trans (ENNReal.ofReal_le_ofReal (wide_price a b hH pn mp g))⟩
  · obtain ⟨u,h,v,g,l⟩ := x.time
    exact ⟨u,h,v.trans (mul_le_mul_of_nonneg_left m (by linarith)),g,l⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) b.le
  · linarith only [w,mul_le_mul_of_nonneg_right k d.le,f,
      mul_le_mul_of_nonneg_left m (by linarith : 0 ≤ R+4)]
  linarith only [w',s,mul_le_mul_of_nonneg_right k b.le]

end Paper

end
end CoulombR3.Section3.TwoChords

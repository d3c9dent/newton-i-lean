-- Adapted from CoulombR3/Section3/SpreadMargins.lean for Newton-I §8.7.
import NewtonI.Spread.Assign
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} [Short B] {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

variable {o u v y : V} {tree : D.IsTree} {z : PhasePoint} {t : I → ℝ} {s₀ : ℝ}
    {x : I → PhasePoint} {a₀ : I ≃ {y : V // y ≠ o}}



variable {c J₀ H : ℝ} {ρ : I → RoughPin → ℝ≥0∞} {k₁ : ℕ}
    {len : 2 ≤ D.dist u v}

variable {W T A Y U E d r O m : ℝ} {i : PairBin N} {price : ℝ≥0∞} {s₁ : ℝ}
  {y₀ : Config I} {F₁ : ℝ}
namespace Layout
variable {h : Layout D I}

variable {t₀ : Sym2 V → ℝ} {J₂ p₁ q₁ : ℝ}

def coverSize (W J : ℝ) := 2*(W+4)+2*J

structure Close (h : Layout D I) (u v : V) (B : Coarse.Kit)
    (L : RoughSpatialField) (J U D₁ : ℝ) (y : Config I) (s : ℝ) (z : PhasePoint) : Prop where
  pos : ‖(move B L s (h.initial B L y u) - move B L s (h.initial B L y v)).1 - z.1‖ ≤ J*D₁*U
  vel : ‖(move B L s (h.initial B L y u) - move B L s (h.initial B L y v)).2 - z.2‖ ≤ J*U

lemma Close.fit {z : PhasePoint} (m : h.Close u v B L J₂ U D₁ y₀ s₁ z)
    (j : 0 ≤ J₂) (x : Point N W H p₁ q₁ (s₁,z) price)
    (w : 1 ≤ W) (k : D₁ ≤ 2*d) (up : 0 < U)
    (g : Valid C (px i) (qx i)) (b : p₁ ≤ 2*px i) (e : q₁ ≤ 2*qx i) :
    move B L s₁ (h.initial B L y₀ u) - move B L s₁ (h.initial B L y₀ v) ∈
      box (coverSize W J₂ * smallSide N U d i) (coverSize W J₂ * otherSide N U i) := by
  obtain ⟨l,r⟩ := box_mem.mp x.box
  dsimp only at l r
  have q := g.right
  rw [box_mem]
  constructor
  · refine (norm_le_norm_sub_add _ z.1).trans ((add_le_add m.pos l).trans ?_)
    have f : J₂*D₁*U ≤ 2*J₂*(d*U) := by
      have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k j) up.le
      linarith
    rw [coverSize,add_comm (2*(W+4)) (2*J₂),add_mul (2*J₂),smallSide]
    exact add_le_add (f.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)))
      ((mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ W+4)).trans
        ((show (W+4)*(2*px i) = 2*(W+4)*px i by ring).le.trans
          (mul_le_mul_of_nonneg_left (le_max_left ..) (by linarith))))
  refine (norm_le_norm_sub_add _ z.2).trans ((add_le_add m.vel r).trans ?_)
  rw [coverSize,otherSide]
  nlinarith [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ W+4)]

lemma weight_inverse (wp : 0 < m) (yp : 0 < Y) (fp : 0 < F₁)
    (a : Y⁻¹ ≤ F₁*D₁*m) (l : D₁ ≤ 2*d) : m⁻¹ ≤ (2*F₁)*Y*d := by
  rw [inv_le_iff_one_le_mul₀ wp]
  have h := (inv_le_iff_one_le_mul₀ yp).mp a
  have x := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left l fp.le) wp.le) yp.le
  linarith

lemma sufficient_width (g : 3 ≤ N) (wp : 0 < m) (yp : 0 < Y) (fp : 0 < F₁)
    (n : m ≤ N^(2:ℝ)) (z : Y*F₁ ≤ N)
    (a : Y⁻¹ ≤ F₁*D₁*m) (l : D₁ ≤ 2) : Limited N D₁ := by
  have pn : 0 < N := by linarith
  have h : 0 < D₁ := pos_of_mul_pos_right (pos_of_mul_pos_left
    ((inv_pos.mpr yp).trans_le a) wp.le) fp.le
  have b : Y * (F₁*D₁*m) ≤ N*D₁*N^2 := by
    rw [←mul_assoc,←mul_assoc]
    norm_cast at n
    gcongr
  refine ⟨?_,l.trans ((show 2 ≤ N by linarith).trans
    (Real.self_le_rpow_of_one_le (by linarith) (by norm_num)))⟩
  rw [Real.rpow_neg pn.le,show N^(3:ℝ) = N^3 by norm_cast, inv_le_iff_one_le_mul₀ (by positivity)]
  have c := (inv_le_iff_one_le_mul₀ yp).mp a
  linarith
end Layout

end
end NewtonI.Spread


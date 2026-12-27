import NewtonI.Fan.Growth

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix Occupation Net
open scoped Classical
set_option maxRecDepth 3800
variable {A : Cover.Family} {B : NewtonExtended} {q : Settings} {n : ℕ} {t u p d U C D G L r b s : ℝ}

namespace Fit
variable (h : Fit B r)
include h

lemma short : Under r (shortPrice B r) 12000 := by
  have hb := h.elm (by positivity : 0 ≤ 4*Real.pi/3) h.ball'
  have a : Under r (smallCells B r) 36 :=
    (h.three.mul (h.two.plus h.self)).mul ((h.cf.mul (hb.pow 2)).mul (h.radius.pow 6))
  have c : Under r (largeCells B r) 34 :=
    h.three.mul ((h.cf.mul (h.ball₃.pow 2)).mul (h.radius.pow 6))
  have d := (h.const (by norm_num : (0:ℝ) ≤ 300) le_rfl).mul a
  exact (d.mul ((h.one.join (a.plus c)).pow 298)).raise (by decide)

lemma mass : Under r (B.Cf*unitBallVolumeR3^2*testRadius B r^6) 33 :=
  (h.cf.mul (h.ball₃.pow 2)).mul (h.radius.pow 6)

lemma ratio : Under r ((15/14:ℝ)^3) 1 := h.const (by norm_num) (by norm_num)

lemma wb : Under r (B.C_WB2 (testRadius B r)) 34 := by
  have hh := h.const (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  have hg := ((((hh.mul h.cf).mul h.ratio).mul (h.ball₃.pow 2)).mul (h.radius.pow 3))
  exact (h.const (by norm_num : (0:ℝ) ≤ 36) (by norm_num)).mul (h.mass.join hg)

lemma max_radius : Under r (2*r + 2*B.C0 + B.Emax) 4 :=
  ((h.two.mul h.self).plus (h.two.mul h.c₀)).plus h.ext

lemma mixed : Under r (B.C_mixed (testRadius B r) (2*r+2*B.C0+B.Emax)) 77 :=
  (h.wb.mul h.mass).root.mul ((h.one.plus h.max_radius).pow 2)

lemma ww : Under r (B.C_WW (testRadius B r) (max r (B.C0+B.Emax)) (2*r+2*B.C0+B.Emax)) 57 := by
  let K := max (2*testRadius B r) (B.C0+B.Emax+r)
  have ha : Under r K 6 := (h.two.mul h.radius).join ((h.c₀.plus h.ext).plus h.self)
  have hk : 1 ≤ K :=
    le_trans (by linarith [B.hC0,B.hEmax,h.low] : 1 ≤ B.C0+B.Emax+r) (le_max_right ..)
  have hb := ((h.cf.mul h.ratio).mul (h.ball₃.pow 2)).mul (h.radius.pow 6)
  have m := (h.const (by norm_num : (0:ℝ) ≤ 64) (by norm_num)).mul (h.mass.join hb)
  have hq := ((h.one.plus h.max_radius).pow 2).quotient (one_le_pow₀ hk (n:=2))
  have hh : Under r ((min K 1)⁻¹ ^ 2) 1 := by
    rw [min_eq_right hk,inv_one,one_pow]
    exact h.one
  rw [max_eq_left h.field]
  exact (m.mul (ha.pow 2)).mul (hh.join hq)

lemma path (k : ℕ) (hk : k < 300) :
    Under r (B.C_path (testRadius B r) r r k) 24000 := by
  apply (h.ww.mul (h.mixed.pow (k-1))).raise
  omega

lemma long : Under r (longPrice B r) 24100 := by
  have he : Under r (∑ k ∈ Finset.range 300, B.C_path (testRadius B r) r r k) (1+24000) := by
    refine ⟨h.low, Finset.sum_nonneg (fun k hk => (h.path k (Finset.mem_range.mp hk)).nn),?_⟩
    apply le_trans (b:=∑ _ ∈ Finset.range 300, r^(24000:ℕ))
    · exact Finset.sum_le_sum fun k hk => (h.path k (Finset.mem_range.mp hk)).le
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_add,pow_one]
    exact mul_le_mul_of_nonneg_right (by simpa using h.num) (pow_nonneg h.self.nn _)
  have hc : Under r (closeCost r) 7 :=
    (h.const (by norm_num) (by norm_num)).mul (h.self.pow 6)
  exact ((h.two.plus hc).mul he).raise (by decide)
end Fit


end
end NewtonI.Fan

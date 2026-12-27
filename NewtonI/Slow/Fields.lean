import NewtonI.Slow.Passages
import NewtonI.Dressed.Mutual

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q M a b c K B d : ℝ}

open Particles Physical Physical.Trial Physical.Prefix
open scoped Interval
variable {A : Cover.Family} {R S : Trial A} {bg : Background} {e : Edge A.n}
  {s t u v Z Y : ℝ} {i j : Fin A.n}
open Binary Linear

def widthPower (r : ℕ) := 2*Settings.power r + 1
def scale (N v : ℝ) := N^(-(1/3:ℝ)+v)
lemma gap_le (p : Small R e v) (ht : t ∈ R.P.J) :
    ‖R.P.y e.l e.r t‖ ≤ A.b^widthPower (profilePower A)*scale R.N v := by
  have h := R.uniform p.stop (R.G.fuse_iso R.L (R.sizes p.stop) p.stop.tests p.listed)
  have hr : (R.G.path e).r (R.G.τ e) ≤ R.C * R.G.Q e :=
    (h.minimal 0 R.P.zero).trans h.initial
  have ht₁ := dist_unit (unit R ht) (unit R (R.G.nearest e))
  have hu := mul_le_of_le_one_right (R.G.QQ e).le ht₁
  have he : A.b^widthPower (profilePower A) = R.C^2*A.b := by
    rw [widthPower,pow_succ,mul_comm 2,pow_mul,R.scale]
  apply (h.radial t ht).trans
  rw [he]
  have hq : 0 ≤ R.G.Q e := (R.G.QQ e).le
  have hc : 1 ≤ R.C := h.one
  have h₁ : R.G.Q e ≤ R.C*R.G.Q e := le_mul_of_one_le_left hq hc
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hr (hu.trans h₁)) (zero_le_one.trans hc))
  rw [← two_mul]
  calc
    _ = R.C^2*2*R.G.Q e := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left A.large (sq_nonneg _)) p.low hq
      (by have := A.bp; positivity)

def shift (R S : Trial A) (e : Edge A.n) (t : ℝ) :=
  A.D.B.E t (S.P.X e.r t + R.P.y e.l e.r t) - S.P.E e.l t
def field (R S : Trial A) (e : Edge A.n) (t : ℝ) := R.P.F e.l e.r t - S.P.F e.l e.r t
def x (R S : Trial A) (e : Edge A.n) (t : ℝ) := R.P.y e.l e.r t - S.P.y e.l e.r t
def w (R S : Trial A) (e : Edge A.n) (t : ℝ) := R.P.v e.l e.r t - S.P.v e.l e.r t
def residual (R S : Trial A) (e : Edge A.n) (t : ℝ) := R.P.g e.l e.r t - S.P.g e.l e.r t
def err (R S : Trial A) (e : Edge A.n) (s t : ℝ) := residual R S e t - residual R S e s
def sec (R S : Trial A) (e : Edge A.n) (t : ℝ) := (R.mutualSystem S e).L t (x R S e t)
def source (R S : Trial A) (e : Edge A.n) (t : ℝ) := sec R S e t + shift R S e t

lemma shift_le (ht : t ∈ R.commonSet S) :
    ‖shift R S e t‖ ≤ A.H*‖x R S e t‖ := by
  have h : S.P.X e.r t + R.P.y e.l e.r t - S.P.X e.l t = x R S e t := by
    change _ = _ - (S.P.X e.l t - S.P.X e.r t)
    abel
  exact (Tube.field_lip A.field (R.P.full (R.common_left S ht)) _ _).trans_eq
    (by rw [h])

lemma tide_shift (A : Cover.Family) (t : ℝ) (a y : R3) :
    tide A.D.B 1 t y (a + (1/2:ℝ) • y) = A.D.B.E t (a+y) - A.D.B.E t a := by
  rw [tide,inv_one,one_smul,add_sub_cancel_right,
    show a+(1/2:ℝ) • y+(1/2:ℝ) • y = a+y by module]

lemma curved (ht : t ∈ R.commonSet S) :
    ‖field R S e t - shift R S e t‖ ≤
      A.R*‖R.P.y e.l e.r t‖*‖R.P.X e.r t-S.P.X e.r t‖ := by
  let y := R.P.y e.l e.r t
  have h := Tube.tide_centre A.field (by norm_num : (0:ℝ)<1)
    (R.P.full (R.common_left S ht)) y (R.P.X e.r t+(1/2:ℝ) • y) (S.P.X e.r t+(1/2:ℝ) • y)
  rw [tide_shift,tide_shift,add_sub_add_right_eq_sub,
    show R.P.X e.r t + y = R.P.X e.l t by
      change _ + (R.P.X e.l t-R.P.X e.r t) = _; abel] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold field shift Prefix.F Prefix.E
  unfold y
  abel

end
end NewtonI.Slow


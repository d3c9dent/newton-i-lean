import CoulombR3.Section3.KickHard
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

namespace Kick
variable {e : LocalEdge P} {F : PulseProfile P e.left e.right} {s a N : ℝ} {l : LocalTestParams}

def token (P : GroupSystem n) (i j : Fin n) (s : ℝ) : RoughPin :=
  (s,segment P i j s)

lemma pre_token (P : GroupSystem n) (i j : Fin n) (s : ℝ) :
    pre (token P i j s) = (s,phaseDiff P i j (pin s)) := pre_cast .. 

lemma token_speed (P : GroupSystem n) (i j : Fin n) (s : ℝ) :
    speed P.N (token P i j s) = P.qScale i j (pin s) := by
  rw [speed,pre_token]; rfl

lemma flip_token (P : GroupSystem n) (i j : Fin n) (s : ℝ) :
    flip (token P i j s) = token P j i s := by
  simp only [token,flip,TreeVolume.reverse P i j]

lemma token_domain (hs : pin s ∈ Icc 0 P.t₁) (f : P.t₁ ≤ B.T)
    (F : PulseProfile P e.left e.right) :
    token P e.left e.right s ∈ domain P.N B.T := by
  refine ⟨P.hN,hs.2.trans f,?_⟩
  rw [pre_token]
  exact norm_pos_iff.mp (F.hsep _ hs)

def aim (U : Pins.Calibration) (M : ℝ) := U.C * (1+M)
def divide (U : Pins.Calibration) (M : ℝ) := U.Cq * (1+M) / U.c

lemma at_band (hg : 1 ≤ M) (k : U.peak B e = some F)
    (hs : pin s ∈ Icc 0 P.t₁) (h : |s-F.tau| ≤ M*F.h) :
    P.r e.left e.right (pin s) ≤ aim U M * F.p ∧
    ∀ t ∈ Icc 0 P.t₁, speed P.N (token P e.left e.right s) * |t-s| ≤
      divide U M * P.r e.left e.right t := by
  obtain ⟨_,fc,fg,fq,_⟩ := U.peak_fits k
  have qp := F.hQ
  have y := U.hC
  have x := U.hc
  have z := zero_lt_one.trans_le U.hq
  have hp := F.p_pos
  have y' : 0 ≤ M := by linarith
  have h' : F.Q*|s-F.tau| ≤ M*F.p := by
    apply (mul_le_mul_of_nonneg_left h qp.le).trans_eq
    rw [PulseProfile.h]; field_simp
  constructor
  · have u := (F.hr _ hs).2
    rw [fg] at u
    have v := (mul_le_mul_of_nonneg_left (projected s _ F.htau.1) qp.le).trans h'
    apply u.trans
    change U.C * (F.p+_) ≤ _
    unfold aim
    linarith only [mul_le_mul_of_nonneg_left v y.le]
  intro t ht
  have a := (F.hq _ hs).2
  rw [fq] at a
  have b := (F.hr _ ht).1
  rw [fc] at b
  change U.c*(F.p+_) ≤ _ at b
  rw [token_speed]
  apply le_trans (mul_le_mul_of_nonneg_right a (abs_nonneg _))
  have est := abs_sub_le t F.tau s
  rw [abs_sub_comm F.tau s] at est
  calc
    _ ≤ U.Cq * (1+M) / U.c * (U.c*(F.p+F.Q*|t-F.tau|)) := by
      rw [div_mul_eq_mul_div, mul_left_comm _ U.c, mul_div_cancel_left₀ _ x.ne']
      linarith only [mul_le_mul_of_nonneg_left est (mul_pos z qp).le,
        mul_le_mul_of_nonneg_left h' z.le, mul_pos z hp,
        show 0 ≤ U.Cq * M * F.Q * |t-F.tau| by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)

end Kick

end
end CoulombR3.Section3.TreeVolume

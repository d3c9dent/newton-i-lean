import NewtonI.Descent.Phase
import NewtonI.Pins.Newtime

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t : ℝ}

def radius (bg : Background) := 2*bg.M+bg.E+1

lemma radius_pos (bg : Background) : 0 < radius bg := by
  unfold radius
  linarith [bg.hM,bg.hE]

lemma centre_position (s : R.Stopped) (hd : R.deep e) (ht : t ∈ R.P.J) :
    ‖R.P.X e.l t + R.P.X e.r t‖ ≤ 2*(A.M+core A) := by
  have u : ∀ v ∈ R.P.J, HasDerivWithinAt (fun z => R.P.X e.l z + R.P.X e.r z)
      (R.P.V e.l v + R.P.V e.r v) R.P.J v := fun v hv =>
    ((R.P.regular.dx hv e.l).add (R.P.regular.dx hv e.r)).hasDerivWithinAt
  have bd := (convex_Icc (0:ℝ) R.P.s).norm_image_sub_le_of_norm_hasDerivWithin_le u
    (fun _ hx => R.center s hd hx) R.P.zero ht
  rw [sub_zero,Real.norm_of_nonneg ht.1] at bd
  have mx (i : Fin A.n) : ‖R.P.X i 0‖ ≤ A.M := by
    unfold Prefix.X
    rw [R.P.regular.initial]
    exact (norm_fst_le _).trans (R.init.compact i)
  have xp := (norm_add_le (R.P.X e.l 0) (R.P.X e.r 0)).trans (add_le_add (mx _) (mx _))
  have h0 : 0 ≤ core A := by unfold core; linarith [A.mass,A.D.B.hEmax]
  have z := bd.trans (mul_le_of_le_one_right (by positivity) ((R.P.full ht).2.trans A.D.B.hT_le_one))
  linarith only [norm_sub_norm_le (R.P.X e.l t+R.P.X e.r t) (R.P.X e.l 0+R.P.X e.r 0),xp,z]

lemma sum_box {x y : PhasePoint} (hx : ‖x.1+y.1‖ ≤ 2*K)
    (hv : ‖x.2+y.2‖ ≤ 2*K) :
    (unpack (x,y)).2 ∈ box K := by
  have h : (unpack (x,y)).2 = (1/2:ℝ) • (x+y) := by
    change y + (1/2:ℝ) • (x-y) = _
    module
  rw [h]
  simp only [box,mem_prod,mem_closedBall,dist_zero_right,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  constructor <;> linarith

lemma centre_box (s : R.Stopped) (hd : R.deep e) (ht : t ∈ R.P.J) (hm : Matches bg A A.n) :
    (unpack (R.P.z t e.l,R.P.z t e.r)).2 ∈ box (radius bg) := by
  have f : radius bg = A.M + core A := by
    unfold radius core
    rw [hm.2.2.2.1,hm.2.2.2.2.1]
    ring
  rw [f]
  apply sum_box (centre_position s hd ht)
  apply (R.center s hd ht).trans
  linarith [A.mass]

lemma kinetic (s : R.Stopped) (hd : R.deep e) (ht : t ∈ R.P.J) :
    0 ≤ Pair.energy R.N⁻¹ (R.P.y e.l e.r t) (R.P.v e.l e.r t) ∧
    Pair.energy R.N⁻¹ (R.P.y e.l e.r t) (R.P.v e.l e.r t) ≤ (2*A.M*R.G.Q e)^2 := by
  let U := R.arc s hd.1
  have h : 1 ≤ U.θ := by unfold U; rw [R.arc_theta]; exact hd.2
  have fast : ¬ U.Far := fun far => by
    have l : U.r 0 / 2 ≤ U.p := (U.far_radius far U.nearest).1
    linarith only [U.deep_start h,l]
  obtain ⟨lo,hi⟩ := U.positive_energy fast ht
  rw [← R.P.ug,← R.arc_Q s hd.1]
  exact ⟨(div_nonneg (sq_nonneg _) (by norm_num)).trans lo,hi⟩

theorem hit (s : R.Stopped) (hd : R.deep e) (ht : t ∈ R.traverse s hd)
    (hm : Matches bg A A.n) (h1 : p ≤ R.G.p e) (h2 : R.G.p e ≤ 8*p)
    (h3 : R.G.Q e ≤ q) :
    (R.P.z t e.l,R.P.z t e.r) ∈ target R.N⁻¹ p q (2*bg.M) (radius bg) := by
  have h := R.traverse_subset s hd ht
  refine ⟨?_,centre_box s hd h hm⟩
  have low : p ≤ R.P.r e.l e.r t := h1.trans (R.G.minimal _ _ h)
  have up : R.P.r e.l e.r t ≤ 2 * R.G.p e := R.traverse_radius s hd ht
  refine ⟨low,show R.P.r e.l e.r t ≤ 16*p by linarith only [up,h2],?_⟩
  obtain ⟨a,b⟩ := kinetic s hd h
  have mp : 0 ≤ 2*A.M := by linarith [A.mass]
  have le := pow_le_pow_left₀ (mul_nonneg mp (R.G.QQ e).le)
    (mul_le_mul_of_nonneg_left h3 mp) 2
  unfold Pair.energy at a b
  change 4*R.N⁻¹ * ‖R.P.y e.l e.r t‖⁻¹ ≤ ‖R.P.v e.l e.r t‖^2 ∧
    ‖R.P.v e.l e.r t‖^2 ≤ 4*R.N⁻¹ * ‖R.P.y e.l e.r t‖⁻¹ + 2*(2*bg.M*q)^2
  rw [← hm.2.2.2.1]
  constructor <;> linarith only [a,b,le]

end
end NewtonI.Descent


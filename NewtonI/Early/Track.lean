import NewtonI.Early.Protect
import NewtonI.Early.Force
import NewtonI.Early.Scale

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Early
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Binary Physical Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t s τ ε : ℝ}
  {n : ℕ} {D : Setup} {x y : Two} {I : NewtonBackground} {err : ℝ} {h : 0 < err}

lemma above (D : Setup) (hp : D.S * D.R ≤ p/2)
    (hy : p ≤ gap x) (h : ‖shift x (D.trace y t)‖ ≤ p/8) :
    D.R ≤ ‖D.y y t‖ ∧ gap x/2 ≤ gap (D.trace y t) := by
  have w := (abs_le.mp (gap_close x (D.trace y t))).2
  have hp' := (norm_nonneg _).trans h
  constructor
  · rw [Setup.y,relX,norm_scale D.hs,le_div_iff₀ D.hs,mul_comm]
    change D.S * D.R ≤ gap (D.trace y t)
    linarith
  linarith

/-- Before the pericentre, only the integral of the force defect has
to be small. The cutoff in the comparison flow stays inactive. -/
theorem compare (P : Arc) (D : Setup) (z : ℝ → Two) (g : ℝ → Config 2)
    (h : Tube.Members D P.n z g 0 P.s ε) (origin : z 0 = y) (sc : D.S = Pair.scale P.n)
    (same : ∀ u, gap (z u) = P.r u) (hp : p ≤ P.p) (cut : D.S*D.R ≤ p/2)
    (he : 0 ≤ ε) (pay : ε * Real.exp (fee D.B.L0 P.θ) < p/8) :
    ∀ u ∈ Icc 0 P.τ, ‖shift (z u) (D.trace y u)‖ ≤ p/8 ∧ D.R ≤ ‖D.y y u‖ := by
  let X := fun u => shift (z u) (D.trace y u)
  let V := fun u => (velocities (z u)-g u) - velocities (D.trace y u)
  let F := fun u => accel D.B P.n u (z u) - accel D.B P.n u (D.trace y u)
  have zin : Icc 0 P.τ ⊆ uIcc 0 P.s := by rw [uIcc_of_le P.orbit.time]; exact Icc_subset_Icc_right P.nearest.2
  have dur : Icc 0 P.τ ⊆ Icc 0 D.B.T :=
    Icc_subset_Icc_right (P.nearest.2.trans h.finish.2)
  have lo (u) (hu : u ∈ Icc 0 P.τ) : p ≤ gap (z u) := by
    rw [same]
    exact hp.trans (P.minimal u (Icc_subset_Icc_right P.nearest.2 hu))
  have x0 : X 0 = 0 := by simp [X,shift,origin,D.initial]
  have v0 : V 0 = 0 := by
    have zero : g 0 = 0 := funext h.reset
    simp [V,zero,origin,D.initial]
  have dx (u) (hu : u ∈ Icc 0 P.τ) : HasDerivWithinAt X (V u+g u) (Icc 0 P.τ) u := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact (((h.dx u (zin hu) i).mono zin).sub ((D.dx y (dur hu) i).mono dur)).congr_deriv
      (by simp only [V,velocities,Pi.add_apply,Pi.sub_apply]; abel)
  have dv (u) (hu : u ∈ Icc 0 P.τ) (b : ‖X u‖ ≤ p/8) :
      HasDerivWithinAt V (F u) (Icc 0 P.τ) u := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have w := (D.dv y (dur hu) i).mono dur
    rw [D.uncut (above D cut (lo u hu) b).1 sc] at w
    exact ((h.dv u (zin hu) i).mono zin).sub w
  have force (u) (hu : u ∈ Icc 0 P.τ) (b : ‖X u‖ ≤ p/8) :
      (P.τ-u)*‖F u‖ ≤ slope D.B.L0 P u * ‖X u‖ := by
    have hr : 0 < gap (z u) := by rw [same]; exact P.rr (Icc_subset_Icc_right P.nearest.2 hu)
    have ac := accel_close D.B P.n u hr (above D cut (lo u hu) b).2
    rw [same] at ac
    exact (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr hu.2)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (slope_dom P D.B.hL0 hu) (norm_nonneg _))
  have close := protect P.nearest.1 (P.nearest.2.trans P.one) he x0 v0 dx dv
    (fun u hu => (pi_norm_le_iff_of_nonneg he).mpr (h.bound u (zin hu)))
    (slope_cont P D.B.L0) (fun u _ => slope_nn P D.B.hL0 u) force
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (slope_fee P D.B.hL0)) he).trans_lt pay)
  exact fun u hu => ⟨close u hu,(above D cut (lo u hu) (close u hu)).1⟩
end
end NewtonI.Early

import NewtonI.Kepler.Regime

/-! Derivatives measured in Sundman time. The independent variable of
the functions stays the physical time; the derivative is multiplied by
the radius. This way all statements include both endpoints. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace
namespace NewtonI.Kepler
noncomputable section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def Sigma (r : ℝ) (f : ℝ → E) (z : E) (s : Set ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt f (r⁻¹ • z) s t

namespace Sigma
variable {r t a b : ℝ} {s : Set ℝ} {f g : ℝ → E} {x y : E} {p q : ℝ → ℝ}

lemma of_deriv (hr : 0 < r) (hf : HasDerivWithinAt f x s t) : Sigma r f (r • x) s t := by
  rwa [Sigma,inv_smul_smul₀ hr.ne']
lemma deriv (hf : Sigma r f x s t) : HasDerivWithinAt f (r⁻¹ • x) s t := hf
lemma continuous (hf : Sigma r f x s t) : ContinuousWithinAt f s t :=
  hf.deriv.continuousWithinAt
lemma mono (hf : Sigma r f x s t) {z : Set ℝ} (h : z ⊆ s) : Sigma r f x z t := hf.deriv.mono h
lemma eq (hf : Sigma r f x s t) (he : x = y) : Sigma r f y s t := he ▸ hf
lemma const (x : E) : Sigma r (fun _ => x) 0 s t := by
  rw [Sigma,smul_zero]; exact hasDerivWithinAt_const t s x
lemma add (hf : Sigma r f x s t) (hg : Sigma r g y s t) : Sigma r (fun u => f u + g u) (x+y) s t := by
  rw [Sigma,smul_add]
  exact hf.deriv.add hg.deriv
lemma sub (hf : Sigma r f x s t) (hg : Sigma r g y s t) : Sigma r (fun u => f u - g u) (x-y) s t := by
  rw [Sigma,smul_sub]
  exact hf.deriv.sub hg.deriv
lemma neg (hf : Sigma r f x s t) : Sigma r (fun u => -f u) (-x) s t := by
  rw [Sigma,smul_neg]; exact hf.deriv.neg
lemma scale (hf : Sigma r f x s t) (c : ℝ) : Sigma r (fun u => c • f u) (c • x) s t := by
  rw [Sigma,smul_comm]; exact hf.deriv.const_smul c
lemma mul (hp : Sigma r p a s t) (hq : Sigma r q b s t) :
    Sigma r (fun u => p u*q u) (a*q t + p t*b) s t := by
  refine (hp.deriv.mul hq.deriv).congr_deriv ?_
  simp only [smul_eq_mul]; ring
lemma times (hp : Sigma r p a s t) (c : ℝ) : Sigma r (fun u => c*p u) (c*a) s t :=
  hp.scale c
lemma smul (hp : Sigma r p a s t) (hf : Sigma r f x s t) :
    Sigma r (fun u => p u • f u) (a • f t + p t • x) s t := by
  refine (hp.deriv.smul hf.deriv).congr_deriv ?_
  rw [smul_eq_mul]
  module
lemma sq (hp : Sigma r p a s t) : Sigma r (fun u => p u ^ 2) (2*p t*a) s t := by
  simp_rw [pow_two]; exact (hp.mul hp).eq (by ring)
lemma inv (hp : Sigma r p a s t) (h : p t ≠ 0) :
    Sigma r (fun u => (p u)⁻¹) (-a / p t ^ 2) s t := by
  refine (hp.deriv.inv h).congr_deriv ?_
  simp only [smul_eq_mul]; ring
lemma div (hp : Sigma r p a s t) (hq : Sigma r q b s t) (h : q t ≠ 0) :
    Sigma r (fun u => p u / q u) ((a*q t-p t*b)/q t^2) s t := by
  refine (hp.deriv.div hq.deriv h).congr_deriv ?_
  simp only [smul_eq_mul]; ring
lemma sqrt (hp : Sigma r p a s t) (h : p t ≠ 0) :
    Sigma r (fun u => Real.sqrt (p u)) (a/(2*Real.sqrt (p t))) s t := by
  refine (hp.deriv.sqrt h).congr_deriv ?_
  simp only [smul_eq_mul]; ring

section Hilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X Y : ℝ → V} {v w : V}

lemma inner (hx : Sigma r X v s t) (hy : Sigma r Y w s t) :
    Sigma r (fun u => ⟪X u,Y u⟫) (⟪v,Y t⟫+⟪X t,w⟫) s t := by
  refine (hx.deriv.inner ℝ hy.deriv).congr_deriv ?_
  rw [real_inner_smul_left,real_inner_smul_right,smul_eq_mul,mul_add]
  ring
lemma norm_sq (hx : Sigma r X v s t) :
    Sigma r (fun u => ‖X u‖^2) (2*⟪X t,v⟫) s t := by
  refine hx.deriv.norm_sq.congr_deriv ?_
  rw [real_inner_smul_right,smul_eq_mul]; ring
lemma norm (hx : Sigma r X v s t) (h : 0 < ‖X t‖) :
    Sigma r (fun u => ‖X u‖) (⟪X t,v⟫ / ‖X t‖) s t := by
  have hd := hx.norm_sq.sqrt (pow_ne_zero _ h.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  exact hd.eq (by ring)
end Hilbert
end Sigma

end
end NewtonI.Kepler

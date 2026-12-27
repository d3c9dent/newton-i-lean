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

lemma scale_energy (D : Setup) (sc : D.S = Pair.scale n) (x : Two) :
    Pair.energy (n:ℝ)⁻¹ (diff x 0 1) (relV x 0 1) = D.S^2 * hamiltonian D.S x := by
  rw [hamiltonian,Pair.energy,Pair.energy,relU,relX,norm_scale D.hs,norm_scale D.hs,
    ← Pair.scale_cube,← sc,inv_div]
  change ‖(x 0).2 - (x 1).2‖^2 / 2 - 2*D.S^3*‖(x 0).1 - (x 1).1‖⁻¹ = _
  have := D.hs
  rw [div_pow,div_eq_mul_inv D.S]
  field_simp

lemma physical_energy (D : Setup) (sc : D.S = Pair.scale n)
    (i : D.input b M y) (hb : 2 ≤ b) (t0 : t ∈ Icc 0 D.B.T)
    (active : ∀ u ∈ Icc 0 t, D.R ≤ ‖D.y y u‖)
    (cap : D.S*b ≤ q) :
    |Pair.energy (n:ℝ)⁻¹ (diff (D.trace y t) 0 1) (relV (D.trace y t) 0 1)| ≤
      (W D.B.L0*q)^2 := by
  have he := Pair.energyC_pos D.B.L0
  have h := D.energy_before hb i t0 active (show t ∈ Icc 0 t from ⟨t0.1,le_rfl⟩)
  rw [scale_energy D sc, abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  rw [show D.S^2 * (Pair.energyC D.B.L0 * b^2) = Pair.energyC D.B.L0 * (D.S*b)^2 by ring,
    mul_pow (W _), W,Real.sq_sqrt (by positivity)]
  have p := D.hs
  apply mul_le_mul (by linarith) (pow_le_pow_left₀ (mul_nonneg p.le (by linarith)) cap _)
    (sq_nonneg _) (by positivity)


end
end NewtonI.Early

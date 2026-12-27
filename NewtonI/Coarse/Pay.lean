import NewtonI.Coarse.Ticket
import NewtonI.Coarse.Solo

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

variable {τ : ℝ} {tag : Set (Ed q)} {I : Type} [Fintype I]
  {data : RoughFieldData B.Tbar B.T} {r : ℕ}
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin}
  {E : Set (Config (Ed q))}
  {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)}
  {s₁ : ℝ} {fixed : {v // ¬outside J v} → RoughPin} {pins : Subtype (outside J) → RoughPin}
  {z₄ : PhasePoint}
open MeasureTheory.Measure

def factor (τ : ℝ) (tag : Set (Ed q)) (e : Ed q) :=
  if e ∈ tag then slowTax n τ else 1

def reduced (τ : ℝ) (tag : Set (Ed q)) (ν : Ed q → Measure RoughPin) (e : Ed q) :=
  (factor τ tag e)⁻¹ • ν e

def Chargeable (B : Kit) (τ : ℝ) (tag : Set (Ed q)) (ν : Ed q → Measure RoughPin) :=
  ∀ e, Control B.Tbar B.T B.R B.M B.D (reduced τ tag ν e)

lemma reduce_slow {m : Measure RoughPin} {N a T R : ℝ}
    (h : Control a T R (N^(-(2/3:ℝ)+15*τ)) (N^(13*τ)) m)
    (hn : 1 ≤ N) (p : 0 ≤ τ) (l : 15*τ ≤ 2/3) :
    Control a T R 1 1 ((slowTax N τ)⁻¹ • m) := by
  have b : 1 ≤ slowTax N τ := by
    simpa [slowTax] using ENNReal.ofReal_le_ofReal (Real.one_le_rpow hn (by positivity : 0 ≤ 13*τ))
  have k : slowTax N τ ≠ 0 := ne_of_gt (zero_lt_one.trans_le b)
  refine ⟨?_,?_,fun g => (h.symm g).smul_measure _⟩
  · rw [smul_apply,smul_eq_mul,ENNReal.ofReal_one]
    have z : N^(-(2/3:ℝ)+15*τ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
    exact (mul_le_mul' (ENNReal.inv_le_one.mpr b) (h.mass.trans (ENNReal.ofReal_le_ofReal z))).trans_eq (by simp)
  obtain ⟨m',g,c⟩ := h.dom
  refine ⟨m',g,?_⟩
  rw [ENNReal.ofReal_one,one_smul]
  intro E
  rw [smul_apply,smul_eq_mul]
  calc
    _ ≤ (slowTax N τ)⁻¹ * (slowTax N τ * FreePin.ref a T R m' E) := by
      apply mul_le_mul_right; exact c E
    _ = _ := by rw [←mul_assoc,ENNReal.inv_mul_cancel k ENNReal.ofReal_ne_top,one_mul]

def taxes (tag : Set (Ed q)) (e : I → Ed q) :=
  (Finset.univ.filter fun i => e i ∈ tag).card

lemma restore (p : 0 < (n:ℝ)) (τ : ℝ) (tag : Set (Ed q)) (ν : Ed q → Measure RoughPin) (e : Ed q) :
    ν e = factor τ tag e • reduced τ tag ν e := by
  have a : factor τ tag e ≠ 0 := by
    rw [factor]; split
    · exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos p _)).ne'
    simp
  have b : factor τ tag e ≠ ⊤ := by
    unfold factor slowTax; split <;> simp
  rw [reduced,smul_smul,ENNReal.mul_inv_cancel a b,one_smul]

lemma Chargeable.finite (h : Chargeable B τ tag ν) (p : 0 < (n:ℝ)) (j : Ed q) :
    IsFiniteMeasure (ν j) := by
  let := (h j).fin
  rw [restore p τ tag ν j]
  apply Measure.smul_finite
  unfold factor slowTax; split <;> simp

theorem Chargeable.pay (h : Chargeable B τ tag ν) (p : 0 < (n:ℝ)) (e : I → Ed q) :
    Measure.pi (fun i => ν (e i)) =
    ENNReal.ofReal ((n:ℝ)^(13*τ*taxes tag e)) •
      Measure.pi (fun i => reduced τ tag ν (e i)) := by
  let := fun i => h.finite p (e i)
  let := fun i => (h (e i)).fin
  have pay : (∏ i, factor τ tag (e i)) = ENNReal.ofReal ((n:ℝ)^(13*τ*taxes tag e)) := by
    simp only [factor,← Finset.prod_filter,Finset.prod_const,slowTax,taxes,
      Real.rpow_mul_natCast p.le,ENNReal.ofReal_pow (by positivity : 0 ≤ (n:ℝ)^(13*τ))]
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply,smul_eq_mul,Measure.pi_pi,←pay,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [restore p τ tag ν (e i),smul_apply,smul_eq_mul]

end
end NewtonI.Coarse

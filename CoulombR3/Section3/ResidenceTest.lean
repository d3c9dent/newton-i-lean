import CoulombR3.Section3.ResidenceWalk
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

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

variable {F : PulseProfile P e.left e.right}

open Anchor
variable (ok : Room r B U A μ n) (h : Facts r B U A P)

open VelocityTest Reduction
variable {b₀ η : ℝ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I D : Full n}
    {S : Set (Fin n)} {o : Option (LocalEdge P)}

variable {D₀ : ℝ}

structure Test (P : GroupSystem n) (i j : Fin n) (K p q : ℝ) : Prop where
  positive : 0 < p
  speed : 0 < q
  above : P.N^(-(1/3:ℝ)) ≤ K*q
  time : ∃ t ∈ Icc 0 P.t₁, P.r i j t ≤ K*p ∧ q ≤ K*P.qScale i j t ∧
    P.r i j t + ‖P.vRel i j t‖ ≤ K*q

lemma Test.swap (z : Test P i j K p q) : Test P j i K p q := by
  obtain ⟨a,b,c,t,d,e,f,g⟩ := z
  refine ⟨a,b,c,t,d,?_⟩
  rw [P.qScale_symm j i]
  unfold GroupSystem.r GroupSystem.vRel at *
  rw [norm_sub_rev (P.x j t),norm_sub_rev (P.v j t)]
  exact ⟨e,f,g⟩

lemma Test.label (s : Test P i j K p q) (x : name e = s(i,j)) :
    Test P e.left e.right K p q := by
  rcases same_at x with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact s
  exact s.swap

def Gain (U : Pins.Calibration) (K : ℝ) := 2*U.Cq*K

structure Buffer (U : Pins.Calibration) (K μ : ℝ) (n : ℕ) : Prop where
  cover : 4*U.Cq^2 ≤ (n:ℝ)^(1/6-3*μ/4)
  room : (K*Gain U K)*base μ n ≤ reserve μ n
  first : 1 ≤ K

lemma buffer (U : Pins.Calibration) (k : 1 ≤ K) (mp : 0 < μ) (ms : μ ≤ mu₀) :
    ∀ᶠ n : ℕ in atTop, Buffer U K μ n := by
  have u : 0 < 1/6-3*μ/4 := by unfold mu₀ at ms;linarith
  filter_upwards [((tendsto_rpow_atTop u).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (4*U.Cq^2)),ample mp (K*Gain U K)] with n a b
  exact ⟨a,b,k⟩

lemma strong (pn : 0 < N) (pp : 0 < p) (pq : 0 < q) (h : 4 ≤ N*p*q^2)
    (l : q ≤ p+u+(Real.sqrt (N*p))⁻¹) : q ≤ 2*(p+u) := by
  have t := mul_pos pn pp
  have z : 2 ≤ Real.sqrt (N*p)*q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt t.le]
    norm_num;exact h
  have v : 2*(Real.sqrt (N*p))⁻¹ ≤ q := by
    rw [←div_eq_mul_inv,div_le_iff₀' (by positivity)]
    exact z
  linarith only [v,l]

lemma strong_at (pn : 0 < N) (pp : 0 < p) (pc : 0 < C)
    (floor : N^(-(1/3:ℝ)) ≤ Q) (width : reserve μ N ≤ p*Q)
    (budget : 4*C^2 ≤ N^(1/6-3*μ/4)) (rad : Q/C ≤ q) :
    4 ≤ N*p*q^2 := by
  have pq := (Real.rpow_pos_of_pos pn _).trans_le floor
  have t := mul_le_mul_of_nonneg_left (mul_le_mul width floor (by positivity)
    (mul_pos pp pq).le) pn.le
  unfold reserve at t
  rw [←Real.rpow_add pn,mul_comm N,←Real.rpow_add_one pn.ne',
    show -(1/2:ℝ)-3*μ/4+ -(1/3:ℝ)+1 = 1/6-3*μ/4 by ring] at t
  have z := budget.trans t
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) rad 2) (mul_pos pn pp).le)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact z.trans_eq (by ring)

end Residence

end
end CoulombR3.Section3.TwoChords

import CoulombR3.Section3.KickCross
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

lemma spread {r u b Y : ℝ} (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ)
    (bn : 0 ≤ b) (nn : 0 ≤ Y) (a : 0 ≤ M) (fit : N ≤ 1) (h : r ∈ Icc 0 N) (g : u ∈ Icc 0 N)
    (sl : ∀ i < k, t i ∈ Icc 0 N) (cost : pathVar k t ≤ M)
    (initial : d 0 r = 0) (dp : ∀ i, ∀ r ∈ Icc 0 N, 0 ≤ d i r)
    (flow : ∀ i, ∀ r ∈ Icc 0 N, ∀ s ∈ Icc 0 N,
      d i s ≤ Real.exp (Restoration.rate B * |s-r|) * (d i r + 2*Y))
    (cross : ∀ i < k, d (i+1) (t i) ≤ d i (t i)+b) :
    d k u ≤ Real.exp (Restoration.rate B*(M+2))* (2*((k:ℝ)+1)*Y+k*b) := by
  let f := fun i => d i (stepTime r t i)
  have m : f 0 = 0 := initial
  have good (i) (l : i ≤ k) : stepTime r t i ∈ Icc 0 N := by
    cases i with
    | zero => exact h
    | succ i => simpa [stepTime] using sl i (by omega)
  have sep {a b : ℝ} (p : a ∈ Icc 0 N) (q : b ∈ Icc 0 N) : |a-b| ≤ 1 :=
    abs_le.mpr ⟨by linarith [p.1,q.2],by linarith [p.2,q.1]⟩
  have bound : ∑ i ∈ Finset.range k, Restoration.length r t i ≤ M+1 := by
    by_cases n : 0 < k
    · exact (duration_cost k r t).trans ((add_le_add (sep (sl 0 n) h) cost).trans_eq (add_comm ..))
    simp [show k = 0 by omega]; linarith
  have p := rate_nn B
  have q := gronwall_chain_bound p nn k f (Restoration.length r t) (fun _ => b)
    m.ge (fun _ _ => abs_nonneg _) (fun _ _ => bn) (by
      intro i hi
      have y := flow i _ (good i hi.le) _ (sl i hi)
      rw [show f (i+1) = d (i+1) (t i) by simp [f,stepTime]]
      exact (cross _ hi).trans (add_le_add y le_rfl))
  rw [m,zero_add,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at q
  have q' : f k ≤ Real.exp (Restoration.rate B*(M+1))*(2*(k:ℝ)*Y+k*b) :=
    q.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left bound p)) (by positivity))
  have v := good k le_rfl
  have cap := Real.one_le_exp (mul_nonneg p (by linarith : 0 ≤ M+1))
  refine (flow k _ v u g).trans ?_
  rw [show M+2 = 1+(M+1) by ring,mul_add (Restoration.rate B),mul_one,Real.exp_add,mul_assoc]
  apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right p (sep g v))) _
    (add_nonneg (dp _ _ v) (by positivity)) (Real.exp_pos _).le
  change f k + 2*Y ≤ _
  linarith only [q',mul_le_mul_of_nonneg_right cap nn]

end Kick

end
end CoulombR3.Section3.TreeVolume

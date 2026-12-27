import CoulombR3.Section3.RestoreTravel
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks
open Coordinates.Range
variable {c : Scene H} {η : ℝ} {e : w.Tiny ε} {x y z : H.verts} {j₁ : Sym2 H.verts}
  {s₀ u₀ : ℝ}

lemma edge_cross (P Q : GroupSystem n) (i j : Fin n) (s : ℝ) :
    err P Q j s ≤ err P Q i s + distE P Q i j s := by
  unfold err distE dy dw
  rw [norm_sub_rev (dx P Q i s),norm_sub_rev (dv P Q i s)]
  linarith only [norm_le_norm_sub_add (dx P Q j s) (dx P Q i s),
    norm_le_norm_sub_add (dv P Q j s) (dv P Q i s)]

lemma chain (T : Twin P Q) (fit : duration P Q ≤ B.T)
    (p : 0 ≤ D) (h : Residual B P Q H D)
    (a : s₀ ∈ common P Q) (t : u₀ ∈ common P Q)
    (v : ℕ → H.verts) (f m : ℕ → ℝ)
    (y : err P Q (v 0) s₀ = 0)
    (fi : ∀ i < k, f i ∈ common P Q)
    (cross : ∀ i < k, distE P Q (v i) (v (i+1)) (f i) ≤ m i)
    (len : ∑ i ∈ Finset.range k, length s₀ f i ≤ M)
    (cost : ∑ i ∈ Finset.range k, m i ≤ C) :
    err P Q (v k) u₀ ≤ Real.exp (rate B*(M+1))* (2*((k:ℝ)+1)*D+C) := by
  let z := fun i => err P Q (v i) (stepTime s₀ f i)
  have z₀ : z 0 = 0 := y
  have b (i) (hi : i < k) : 0 ≤ m i :=
    le_trans (by unfold distE; positivity) (cross i hi)
  have p' := rate_nn B
  have q := gronwall_chain_bound p' p k z (length s₀ f) m z₀.ge (fun _ _ => abs_nonneg _) b
    (fun i hi => by
      have u := transfer T fit p h (v i) (reach_time a fi hi.le) (fi i hi)
      have s : stepTime s₀ f (i+1) = f i := by simp [stepTime]
      unfold z
      rw [s]
      apply (edge_cross ..).trans
      apply add_le_add _ (cross i hi)
      apply u.trans
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
  rw [z₀,zero_add] at q
  have nn : 0 ≤ C := (Finset.sum_nonneg (fun i hi => b i (Finset.mem_range.mp hi))).trans cost
  have lg : 0 ≤ M := (Finset.sum_nonneg (fun i _ => abs_nonneg _)).trans len
  have cap := Real.one_le_exp (mul_nonneg p' lg)
  have ms := (Finset.sum_nonneg (s:=Finset.range k) (f:=m) (fun i hi => b i (Finset.mem_range.mp hi)))
  have q' : z k ≤ Real.exp (rate B*M)*(2*(k:ℝ)*D+C) :=
    q.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left len p'))
      (add_le_add_right cost _) (by positivity) (Real.exp_pos _).le)
  have last := reach_time a fi (le_refl k)
  refine (transfer T fit p h (v k) last t).trans ?_
  rw [mul_add (rate B),mul_one,Real.exp_add,mul_comm (Real.exp (rate B*M)),mul_assoc]
  apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right p'
    (apart (fit.trans B.hT_le_one) last t))) _ (add_nonneg (phase_nn ..) p) (Real.exp_pos _).le
  change z k + D ≤ _
  linarith only [q',mul_le_mul_of_nonneg_right cap p,p]

end
end CoulombR3.Section3.Restoration

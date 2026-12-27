import CoulombR3.Section3.AnchorHeight
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

def cap (B : ExtendedBackground) (R : ℝ) := 2*R + 2*B.Emax
def threshold (B : ExtendedBackground) (N R : ℝ) := N⁻¹ / (1 + cap B R ^ 2)
lemma th_pos (B : ExtendedBackground) (p : 0 < N) (R : ℝ) :
    0 < threshold B N R := by unfold threshold; positivity

structure Init (N R : ℝ) (x : Pair) : Prop where
  pn : 0 < N
  big : 1 ≤ R
  phase : ‖x‖ ≤ R
  away : 0 < ‖sep x‖
  pot : N⁻¹ * ‖sep x‖⁻¹ ≤ R

lemma Init.energy (h : Init N R x) : height N x ≤ 2*R := by
  have u := hsq h.pn x
  have l := (norm_snd_le x.1).trans ((norm_fst_le x).trans h.phase)
  have m := (norm_snd_le x.2).trans ((norm_snd_le x).trans h.phase)
  unfold hamiltonian at u
  nlinarith [h.big,h.pot,sq_le_sq₀ (norm_nonneg x.1.2) ((norm_nonneg x).trans h.phase) |>.mpr l,
    sq_le_sq₀ (norm_nonneg x.2.2) ((norm_nonneg x).trans h.phase) |>.mpr m,Real.sqrt_nonneg (1+hamiltonian N x)]

lemma away (p : 0 < N) (nz : 0 < ‖sep x‖) (h : height N x ≤ cap B R) :
    threshold B N R < ‖sep x‖ := by
  have l := pow_le_pow_left₀ (show 0 ≤ height N x from Real.sqrt_nonneg _) h 2
  rw [hsq p x,hamiltonian] at l
  have u : N⁻¹ * ‖sep x‖⁻¹ < 1+cap B R^2 := by
    nlinarith [sq_nonneg ‖x.1.2‖,sq_nonneg ‖x.2.2‖]
  rw [←div_eq_mul_inv,div_lt_iff₀ nz] at u
  rw [threshold,div_lt_iff₀ (by positivity),mul_comm]
  exact u

def run (B : ExtendedBackground) (N R s : ℝ) (x : Pair) : ℝ → Pair :=
  if p : 0 < N then (truncate p (th_pos B p R)).solve B s x else fun _ => x

lemma run_cont (B : ExtendedBackground) (N R : ℝ) :
    Continuous (fun p : (ℝ × Pair) × ℝ => run B N R p.1.1 p.1.2 (clock B p.2)) := by
  by_cases h : 0 < N
  · simp only [run,dite_eq_left h]
    exact Cut.joint _ _
  simp only [run,dite_eq_right h]
  exact continuous_fst.snd

lemma begin_at (h : s ∈ Icc 0 B.T) (N R : ℝ) (x : Pair) : run B N R s x s = x := by
  unfold run
  split
  next p =>
    have e := (truncate p (th_pos B p R)).initial B s x
    rwa [clock_eq h] at e
  rfl

lemma duration (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T) : |t-s| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ht.1,hs.2,B.hT_le_one],by linarith [ht.2,hs.1,B.hT_le_one]⟩

lemma within (x₀ : Init N R x) (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T)
    (l : ∀ u ∈ uIcc s t, threshold B N R ≤ ‖sep (run B N R s x u)‖) :
    height N (run B N R s x t) ≤ cap B R := by
  have d : ∀ u ∈ uIcc s t, Differential B N (run B N R s x) u := by
    simp only [run,dite_eq_left x₀.pn] at l ⊢
    exact fun u hu => exact_at _ _ (uIcc_subset_Icc hs ht hu) (l _ hu)
  have h := height_change x₀.pn d (fun _ m => (th_pos B x₀.pn _).trans_le (l _ m))
  rw [begin_at hs,Real.norm_eq_abs] at h
  unfold cap
  linarith [x₀.energy,le_abs_self (height N (run B N R s x t) - height N x),
    mul_le_of_le_one_right B.hEmax (duration hs ht)]

lemma stay (x₀ : Init N R x) (hs : s ∈ Icc 0 B.T) :
    ∀ t ∈ Icc 0 B.T, threshold B N R < ‖sep (run B N R s x t)‖ := by
  have c : ContinuousOn (run B N R s x) (Icc 0 B.T) := by
    simp only [run,dite_eq_left x₀.pn]
    exact (Cut.path _ _ _ _).mono (fun _ h => Cut.inside h)
  have v := (c.fst.fst.sub c.snd.fst).norm
  have h : ContinuousOn (fun t => threshold B N R - ‖sep (run B N R s x t)‖)
      (Icc 0 B.T) := continuousOn_const.sub v
  intro y hy
  apply sub_neg.mp
  refine bootstrap hs h ?_ ?_ y hy
  · rw [begin_at hs]
    exact sub_neg.mpr (away x₀.pn x₀.away (x₀.energy.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) B.hEmax))))
  intro t ht u
  have v : ∀ y ∈ uIcc s t, threshold B N R ≤ ‖sep (run B N R s x y)‖ :=
    fun y m => sub_nonpos.mp (u y m)
  exact sub_neg.mpr (away x₀.pn ((th_pos B x₀.pn R).trans_le (v _ right_mem_uIcc))
    (within x₀ hs ht v))

end
end CoulombR3.Section3.Anchor

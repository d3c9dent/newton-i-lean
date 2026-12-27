import CoulombR3.Section3.AnchorBarrier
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

def follow (B : ExtendedBackground) (N R s : ℝ) (x : Pair) (t : ℝ) : Pair :=
  let u := run B N R s x (clock B t)
  (castPin t u.1,castPin t u.2)

lemma follow_cont (B : ExtendedBackground) (N R : ℝ) :
    Continuous (fun p : (ℝ × Pair) × ℝ => follow B N R p.1.1 p.1.2 p.2) := by
  have c := run_cont B N R
  have m : Continuous fun p : (ℝ × Pair) × ℝ => min p.2 0 := continuous_snd.min continuous_const
  exact ((c.fst.fst.add (m.smul c.fst.snd)).prodMk c.fst.snd).prodMk
    ((c.snd.fst.add (m.smul c.snd.snd)).prodMk c.snd.snd)

lemma follow_eq (ht : t ∈ Icc 0 B.T) (N R s : ℝ) (x : Pair) :
    follow B N R s x t = run B N R s x t := by
  simp only [follow,clock_eq ht,cast_zero t ht.1]

lemma follow_at (ht : t ≤ B.T) (N R s : ℝ) (x : Pair) :
    follow B N R s x t = (castPin t (run B N R s x (pin t)).1,castPin t (run B N R s x (pin t)).2) := by
  rw [follow,clock,max_comm,min_eq_right (max_le ht B.hT.le)]
  rfl

lemma exact_run (x₀ : Init N R x) (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T) :
    Differential B N (run B N R s x) t := by
  have l := stay x₀ hs t ht
  simp only [run,dite_eq_left x₀.pn] at l ⊢
  exact exact_at _ _ ht l.le

lemma norm_travel {f g : ℝ → R3} (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T)
    (d : ∀ t ∈ Icc 0 B.T, HasDerivAt f (g t) t)
    (v : ∀ t ∈ Icc 0 B.T, ‖g t‖ ≤ M) (nn : 0 ≤ M) : ‖f t‖ ≤ ‖f s‖+M := by
  have h := (convex_Icc (0:ℝ) B.T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=g) (fun t h => (d t h).hasDerivWithinAt) v hs ht
  exact (norm_le_norm_sub_add _ (f s)).trans (by
    rw [add_comm]; exact add_le_add le_rfl
      (h.trans (mul_le_of_le_one_right nn (duration hs ht))))

lemma bounded_run (x₀ : Init N R x) (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T) :
    ‖run B N R s x t‖ ≤ R+2*cap B R := by
  have rc := (zero_le_one' ℝ).trans x₀.big
  have nn : 0 ≤ 2*cap B R := by unfold cap;positivity [B.hEmax]
  have v (t : ℝ) (h : t ∈ Icc 0 B.T) :=
    mul_le_mul_of_nonneg_left (within x₀ hs h
      (fun u m => (stay x₀ hs u (uIcc_subset_Icc hs h m)).le)) (by norm_num : (0:ℝ) ≤ 2)
  have l (t) (h : t ∈ Icc 0 B.T) := (speeds x₀.pn _).1.trans (v t h)
  have r (t) (h : t ∈ Icc 0 B.T) := (speeds x₀.pn _).2.trans (v t h)
  have u := norm_travel hs ht (fun _ m => (exact_run x₀ hs m).x₁) l nn
  have w := norm_travel hs ht (fun _ m => (exact_run x₀ hs m).x₂) r nn
  rw [begin_at hs] at u w
  refine max_le (max_le ?_ ((l _ ht).trans (le_add_of_nonneg_left rc)))
    (max_le ?_ ((r _ ht).trans (le_add_of_nonneg_left rc)))
  · exact u.trans (add_le_add ((norm_fst_le x.1).trans ((norm_fst_le x).trans x₀.phase)) le_rfl)
  exact w.trans (add_le_add ((norm_fst_le x.2).trans ((norm_snd_le x).trans x₀.phase)) le_rfl)

def phaseCap (B : ExtendedBackground) (R : ℝ) := 2*(R+2*cap B R)

theorem bounded_follow (x₀ : Init N R x) (hs : s ∈ Icc 0 B.T) (ht : t ∈ Kick.span B) :
    ‖follow B N R s x t‖ ≤ phaseCap B R := by
  have l : -1 ≤ t := by linarith [ht.1,B.hTbar_le,B.hT_le_one]
  have u := bounded_run x₀ hs (clock_mem B t)
  exact max_le ((cast_one l _).trans (mul_le_mul_of_nonneg_left
    ((norm_fst_le _).trans u) (by norm_num)))
    ((cast_one l _).trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans u) (by norm_num)))

end
end CoulombR3.Section3.Anchor

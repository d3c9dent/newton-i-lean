import CoulombR3.Section3.SpreadEstimate
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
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
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

def Mild (f : ℕ → ℝ≥0∞) := ∀ x : ℝ, 0 < x → ∀ᶠ n in atTop, f n ≤ power n x

namespace Mild
variable {f g : ℕ → ℝ≥0∞}
lemma mono (h : Mild f) (m : ∀ᶠ n in atTop, g n ≤ f n) : Mild g :=
  fun x l => (m.and (h x l)).mono fun _ u => u.1.trans u.2

lemma const {c : ℝ≥0∞} (h : c ≠ ⊤) : Mild (fun _ => c) := by
  intro x p
  simpa only [pow_zero,mul_one,power_zero] using VelocityTest.amount p c h 0
lemma real (c : ℝ) : Mild (fun _ => ENNReal.ofReal c) := const ENNReal.ofReal_ne_top
lemma log : Mild (fun n => ENNReal.ofReal (Real.log n)) := by
  intro x p
  simpa only [pow_one,one_mul,power_zero,mul_one] using VelocityTest.amount p 1 ENNReal.one_ne_top 1
lemma mul (h : Mild f) (i : Mild g) : Mild (fun n => f n*g n) := by
  intro x p
  filter_upwards [h _ (half_pos p),i _ (half_pos p),eventually_ge_atTop 1] with n a b k
  have pn : 0 < (n:ℝ) := by exact_mod_cast k
  exact (mul_le_mul' a b).trans_eq (by rw [←power_plus pn,add_halves])

lemma add (h : Mild f) (i : Mild g) : Mild (fun n => f n+g n) := by
  intro x p
  filter_upwards [h _ (half_pos p),i _ (half_pos p),
    amount (show x/2 < x by linarith) 2 (by norm_num) 0] with n a b c
  refine (add_le_add a b).trans ?_
  simpa only [pow_zero,mul_one,two_mul] using c

lemma pow (h : Mild f) (l : ℕ) : Mild (fun n => f n^l) := by
  induction l with
  | zero => simpa only [pow_zero] using const (show (1:ℝ≥0∞) ≠ ⊤ from ENNReal.one_ne_top)
  | succ l ih => simp only [pow_succ];exact ih.mul h

lemma times {a b : ℕ → ℝ} (h : Mild (fun n => ENNReal.ofReal (a n)))
    (i : Mild (fun n => ENNReal.ofReal (b n))) (p : ∀ᶠ n in atTop, 0 ≤ a n) :
    Mild (fun n => ENNReal.ofReal (a n*b n)) := by
  exact (h.mul i).mono (p.mono fun n j => (ENNReal.ofReal_mul j).le)

lemma plus {a b : ℕ → ℝ} (h : Mild (fun n => ENNReal.ofReal (a n)))
    (i : Mild (fun n => ENNReal.ofReal (b n))) :
    Mild (fun n => ENNReal.ofReal (a n+b n)) :=
  (h.add i).mono (Eventually.of_forall fun _ => ENNReal.ofReal_add_le ..)

lemma bins : Mild (fun n => (count n : ℝ≥0∞)) := by
  refine ((real (6/Real.log 2+1)).times log (Eventually.of_forall fun _ =>
    by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity)).mono ?_
  filter_upwards [eventually_ge_atTop 3] with n m
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (count_le (by exact_mod_cast m : 3 ≤ (n:ℝ)))

end Mild

end
end CoulombR3.Section3.Spread

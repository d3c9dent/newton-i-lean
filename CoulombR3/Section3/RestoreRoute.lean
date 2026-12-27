import CoulombR3.Section3.RestoreTravelBound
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

namespace Duo
variable (h : Duo w B U M ε d Z D A k b c T)
include h

lemma landing (a : H.Adj x y) : activeTime c x y ∈ common P Q := by
  unfold activeTime
  split
  · exact ⟨le_max_right ..,h.anchor _⟩
  exact h.stamp a

lemma pair_budget : (edges c.R).card ≤ w.g := by
  rw [h.l.pairs]
  exact pair_count (by rw [T.l.size]; exact h.hn1.le) (w.mono.antitone (Nat.zero_le _)) h.l.chosen

lemma travel (a : s₀ ∈ common P Q) (f : ℕ → H.verts) {l : ℕ} (s : InjOn f (Iic l))
    (p : ∀ i < l, H.Adj (f i) (f (i+1))) :
    (∑ i ∈ Finset.range l, length s₀ (fun j => activeTime c (f j) (f (j+1))) i) ≤
      1 + w.variation Z k b * B.T + 2*w.g := by
  let t := fun i => pin (c.t s((f i).val,(f (i+1)).val))
  let τ := fun i => activeTime c (f i) (f (i+1))
  have v : pathVar l t ≤ w.variation Z k b * B.T :=
    h.l.tracks l (fun i => (f i).val) (fun _ hi _ hj q => s hi hj (Subtype.ext q)) p
  have al := h.fit.trans B.hT_le_one
  have d := count_trail s (edges c.R) (fun i => |τ i - t i|) zero_le_one
    (fun i hi => apart al (h.stamp (p i hi)) (h.landing (p i hi))) (fun i _ q => by
      have n : ¬ c.R.Adj (f i) (f (i+1)) := fun e => q (edges_iff.mpr e)
      simp [τ,activeTime,n,t])
  have q : (∑ i ∈ Finset.range l, |τ i-t i|) ≤ (w.g:ℝ) :=
    d.trans (by rw [mul_one]; exact_mod_cast h.pair_budget)
  have u := (change_cost l τ t).trans (add_le_add v (mul_le_mul_of_nonneg_left q (by norm_num)))
  by_cases l0 : 0 < l
  · have a₀ : |τ 0 - s₀| ≤ 1 := apart al a (h.landing (p 0 l0))
    exact (duration_cost l s₀ τ).trans ((add_le_add a₀ u).trans_eq (by ring))
  have a₀ : 0 ≤ pathVar l t := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [show l = 0 by omega]
  simp only [Finset.range_zero,Finset.sum_empty]
  linarith [Nat.cast_nonneg (α:=ℝ) w.g]

end Duo

end
end CoulombR3.Section3.Restoration

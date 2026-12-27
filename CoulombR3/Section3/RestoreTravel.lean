import CoulombR3.Section3.RestoreGronwall
import CoulombR3.Section3.RestoreShrink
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

def stepTime (r : ℝ) (f : ℕ → ℝ) (i : ℕ) := if i = 0 then r else f (i-1)
def length (r : ℝ) (f : ℕ → ℝ) (i : ℕ) := |f i - stepTime r f i|
lemma reach_time {r : ℝ} {f : ℕ → ℝ} (a : r ∈ common P Q) (m : ∀ i < k, f i ∈ common P Q)
    (hi : i ≤ k) : stepTime r f i ∈ common P Q := by
  cases i with
  | zero => exact a
  | succ i => simpa [stepTime] using m i (by omega)

lemma duration_cost (k : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range k, length r f i) ≤ |f 0-r| + pathVar k f := by
  cases k with
  | zero => simp [pathVar]
  | succ k =>
    rw [Finset.sum_range_succ',add_comm]
    unfold pathVar
    rw [Nat.succ_sub_one]
    exact le_of_eq (congrArg₂ (·+·) rfl
      (Finset.sum_congr rfl (fun i _ => by simp [length,stepTime,abs_sub_comm])))

lemma change_cost (k : ℕ) (f g : ℕ → ℝ) :
    pathVar k f ≤ pathVar k g + 2*∑ i ∈ Finset.range k, |f i-g i| := by
  let J := fun i => |f i-g i|
  have q : (∑ i ∈ Finset.range (k-1), J i) ≤ ∑ i ∈ Finset.range k, J i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => abs_nonneg _)
  have r : (∑ i ∈ Finset.range (k-1), J (i+1)) ≤ ∑ i ∈ Finset.range k, J i := by
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one, Finset.sum_range_succ']
      exact le_add_of_nonneg_right (abs_nonneg _)
  unfold pathVar
  rw [two_mul]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add q r))
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold J
  linarith only [abs_sub_le (f i) (g i) (f (i+1)),abs_sub_le (g i) (g (i+1)) (f (i+1)),
    abs_sub_comm (g (i+1)) (f (i+1))]

variable {V : Type} {f : ℕ → V}
def linkAt (f : ℕ → V) (i : ℕ) := s(f i,f (i+1))

lemma no_repeat (s : InjOn f (Iic k)) : InjOn (linkAt f) (Finset.range k) := by
  intro i hi j hj he
  replace hi := Finset.mem_range.mp hi
  replace hj := Finset.mem_range.mp hj
  rcases Sym2.eq_iff.mp he with a|a
  · exact s (show i ≤ k by omega) (show j ≤ k by omega) a.1
  have q := s (show i ≤ k by omega) (show j+1 ≤ k by omega) a.1
  have p := s (show i+1 ≤ k by omega) (show j ≤ k by omega) a.2
  omega

lemma count_trail (s : InjOn f (Iic k)) (X : Finset (Sym2 V))
    (p : ℕ → ℝ) (bp : 0 ≤ C)
    (b : ∀ i < k, p i ≤ C) (off : ∀ i < k, linkAt f i ∉ X → p i = 0) :
    (∑ i ∈ Finset.range k, p i) ≤ X.card * C := by
  let J := (Finset.range k).filter (fun i => linkAt f i ∈ X)
  have c : J.card ≤ X.card := Finset.card_le_card_of_injOn (linkAt f)
    (fun _ h => (Finset.mem_filter.mp h).2)
    ((no_repeat s).mono fun _ h => (Finset.mem_filter.mp h).1)
  rw [← Finset.sum_subset (show J ⊆ Finset.range k from Finset.filter_subset ..)
    (fun i h n => off i (Finset.mem_range.mp h) (fun e => n (Finset.mem_filter.mpr ⟨h,e⟩)))]
  refine (Finset.sum_le_card_nsmul J p C (fun i h => b i
    (Finset.mem_range.mp (Finset.mem_filter.mp h).1))).trans ?_
  rw [nsmul_eq_mul]; gcongr

end
end CoulombR3.Section3.Restoration

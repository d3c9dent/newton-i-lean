import CoulombR3.Section3.PinsTheorem
import CoulombR3.Section3.Pins
import CoulombR3.Section2.SyncLags
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



/-! Successive choices in (coordpowers). The quantities indexed by j start at zero. -/
namespace Powers
variable (g : ℕ) (α x : ℝ)

def count := 4*g+10

def smaller (b : ℝ) := min (b/2) (min α (1/100)/(2*((size g b:ℝ)+1)))

def wide (j : ℕ) : ℝ := Nat.rec (x/10^8) (fun _ b => smaller g α b / 100000) j

def fine (j : ℕ) := smaller g α (wide g α x j)

def next := min (x/2) (fine g α x (count g - 1) / (10^6 * ((g:ℝ)+1)))

def levels (i : ℕ) : ℝ := Nat.rec x (fun _ v => next g α v) i

variable {g α x}

lemma smaller_bounds (ha : 0 < α) {b : ℝ} (hb : 0 < b) (g : ℕ) :
    0 < smaller g α b ∧ smaller g α b < b ∧
    smaller g α b * ((size g b:ℝ)+1) < min α (1/100) := by
  have u : 0 < min α (1/100) := by positivity
  refine ⟨by unfold smaller; positivity,(min_le_left ..).trans_lt (by linarith),?_⟩
  have d := le_of_eq_of_le (rfl : smaller g α b = _)
    (show smaller g α b ≤ min α (1/100)/(2*((size g b:ℝ)+1)) from min_le_right ..)
  rw [le_div_iff₀ (by positivity)] at d
  linarith

lemma wide_pos (ha : 0 < α) (hx : 0 < x) (g j : ℕ) : 0 < wide g α x j := by
  induction j with
  | zero => change 0 < x/10^8; positivity
  | succ j ih => exact div_pos (smaller_bounds ha ih g).1 (by norm_num : (0:ℝ) < 100000)

lemma fine_bounds (ha : 0 < α) (hx : 0 < x) (g j : ℕ) :
    0 < fine g α x j ∧ fine g α x j < wide g α x j ∧
    fine g α x j < α ∧ fine g α x j * (size g (wide g α x j):ℝ) < min α (1/100) := by
  obtain ⟨p,q,r⟩ := smaller_bounds ha (wide_pos ha hx g j) g
  refine ⟨p,q,?_,?_⟩
  · unfold fine
    nlinarith [r.trans_le (min_le_left ..),Nat.cast_nonneg (α:=ℝ) (size g (wide g α x j))]
  unfold fine
  linarith

lemma next_bounds (ha : 0 < α) (hx : 0 < x) (g : ℕ) :
    0 < next g α x ∧ next g α x < x ∧
    1000000*((g:ℝ)+1)*next g α x ≤ fine g α x (count g-1) := by
  have q := (fine_bounds ha hx g (count g-1)).1
  refine ⟨by unfold next; positivity,(min_le_left ..).trans_lt (by linarith),?_⟩
  rw [mul_comm]
  apply (le_div_iff₀ (by positivity)).mp
  exact (min_le_right ..).trans_eq (by norm_num)

lemma levels_pos (ha : 0 < α) (hx : 0 < x) (g i : ℕ) : 0 < levels g α x i := by
  induction i with
  | zero => exact hx
  | succ i ih => exact (next_bounds ha ih g).1

lemma decrease (ha : 0 < α) (hx : 0 < x) (g : ℕ) :
    StrictAnti (levels g α x) :=
  strictAnti_nat_of_succ_lt (fun i => (next_bounds ha (levels_pos ha hx g i) g).2.1)

lemma slots (ha : 0 < α) (hx : 0 < x) {d : ℝ} (hd : 0 < d)
    (hd' : d < levels g α x (g+1)/100000) : Slots g (levels g α x) d :=
  ⟨hd,hd',fun i _ => decrease ha hx g (Nat.lt_succ_self i)⟩

def list (ha : 0 < α) (hx : 0 < x) {ε : ℝ} (he : 0 < ε)
    (he' : ε ≤ levels g α x (g+1)) (i : ℕ) (hi : i ≤ g) : CoordPowers (count g) where
  G := g
  ν := levels g α x i
  ν' := levels g α x (i+1)
  ε := ε
  a j := fine g α (levels g α x i) j
  b j := wide g α (levels g α x i) j
  hν_pos := levels_pos ha hx _ _
  hν_lt := decrease ha hx g (Nat.lt_succ_self i)
  hε_pos := he
  ha_pos j := (fine_bounds ha (levels_pos ha hx g i) g j).1
  hb_pos j := wide_pos ha (levels_pos ha hx g i) g j
  hb1 _ := by
    change levels g α x i / 10^8 < _
    linarith [levels_pos ha hx g i]
  hb_step j _ := by
    change fine g α (levels g α x i) j / 100000 < fine g α (levels g α x i) j / 10000
    linarith [(fine_bounds ha (levels_pos ha hx g i) g j).1]
  ha_le_b j := (fine_bounds ha (levels_pos ha hx g i) g j).2.1
  hlast _ := by
    have n : 1000000*((g:ℝ)+1)*levels g α x (i+1) ≤
        fine g α (levels g α x i) (count g-1) :=
      (next_bounds ha (levels_pos ha hx g i) g).2.2
    have l := he'.trans ((decrease ha hx g).antitone (Nat.succ_le_succ hi))
    change 100*((g:ℝ)+1)*(ε+levels g α x (i+1)) <
      fine g α (levels g α x i) (count g-1)/1000
    nlinarith [Nat.cast_nonneg (α:=ℝ) g]

end Powers


end
end CoulombR3.Section3.Pins

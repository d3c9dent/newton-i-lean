import CoulombR3.Section3.CoordinatesMask
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Set (Fin n)}

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

open Reduction.Blocks
variable {M : SimpleGraph V} {i j : V} {t u : ℝ}

namespace Layout

def jumpSign (s t u : ℝ) : ℝ := (if u ≤ t then 1 else 0) - (if u ≤ s then 1 else 0)

lemma jump_unit (s t u : ℝ) : |jumpSign s t u| ≤ 1 := by
  unfold jumpSign
  split_ifs <;> norm_num

lemma across (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (u : ℝ)
    (i : V) (x : R3) (s t : ℝ) :
    L.column ha A u i x t = step ha A t s (L.column ha A u i x s) +
      jumpSign s t u • step ha A t u (fire i x) := by
  have h (t : ℝ) : L.column ha A u i x t =
      (if u ≤ t then (1:ℝ) else 0) • step ha A t u (fire i x) -
        evolution ha A t (put V (L.adjust ha A u (fire i x))) := by
    unfold column green kick
    rw [sub_apply]
    split <;> simp [forward]
  rw [h t,h s,jumpSign,map_sub,map_smul,sub_smul]
  simp only [step,ContinuousLinearMap.comp_apply,back_evo]
  abel

lemma without (sepA : Separate M A) (i j : V) (h : ¬ M.Reachable j i) (u : ℝ)
    (x : R3) {s t} (_hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) (hu : u ∈ Icc 0 a) :
    L.column ha A u i x t j = step ha A t s (L.column ha A u i x s) j := by
  have shut : Shut M j (fire i x) := by
    intro k hk
    have n : k.val ≠ i.val := fun e => h ((Subtype.ext e : k = i) ▸ hk)
    rw [fire_apply,ite_eq_right n]; rfl
  rw [L.across ha A u i x s t,Pi.add_apply,Pi.smul_apply,
    sepA.zero_step shut ha ht hu j .rfl,smul_zero,add_zero]

lemma entered (sepA : Separate M A) (i j : V) (u : ℝ) (x : R3)
    {s t} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a)
    (h : Shut M j (L.column ha A u i x s)) :
    L.column ha A u i x t j = jumpSign s t u • step ha A t u (fire i x) j := by
  rw [L.across ha A u i x s t,Pi.add_apply,Pi.smul_apply,
    sepA.zero_step h ha ht hs j .rfl,zero_add]

lemma entry_position (sepA : Separate M A) (i j : V) (u : ℝ) (x : R3)
    {s} (hs : s ∈ Icc 0 a) (hu : u ∈ Icc 0 a)
    (h : Shut M j (L.column ha A u i x s)) :
    pos j (L.column ha A u i x u) = 0 := by
  change (L.column ha A u i x u j).1 = 0
  rw [entered sepA i j u x hs hu h,step,ContinuousLinearMap.comp_apply,evo_back,fire_apply]
  exact smul_zero _

end Layout

end
end CoulombR3.Section3.Coordinates

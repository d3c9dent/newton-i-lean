import CoulombR3.Section3.CountCenter
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


abbrev Trees (V : Type) := {D : SimpleGraph V // D.IsTree}
abbrev Colors (V : Type) := V → Fin 3
def color (t : Trees V) : Colors V := fun x =>
  if x ∈ base t.2 then 0 else if up t.2 x ∈ base t.2 then 1 else 2
def nextColor (i : Fin 3) : Fin 3 := if i = 2 then 1 else 0
def pop (c : Colors V) (i : Fin 3) := Fintype.card {x // c x = i}

lemma pop_sum (c : Colors V) : pop c 0 + pop c 1 + pop c 2 = Fintype.card V := by
  have t := Fintype.sum_fiberwise c (fun _ => (1:ℕ))
  simpa [Fin.sum_univ_three,pop,add_assoc] using t

lemma pop_center (t : Trees V) : pop (color t) 0 = height t.val := by
  rw [pop,Fintype.card_subtype,←base_card t.property]
  apply congrArg Finset.card
  ext x
  simp [color]
  split_ifs <;> simp_all

lemma next_eq (t : Trees V) (x : V) :
    color t (up t.2 x) = nextColor (color t x) := by
  by_cases a : x ∈ base t.2
  · simp [color,a,from_base t.2 a,nextColor]
  by_cases b : up t.2 x ∈ base t.2
  · simp [color,a,b,nextColor]
  simp [color,a,b,from_outer,nextColor]

abbrev Codes (c : Colors V) := ∀ x : V, {y // c y = nextColor (c x)}

lemma codes_card (c : Colors V) :
    Fintype.card (Codes c) = (pop c 0) ^ pop c 0 * (pop c 0) ^ pop c 1 *
      (pop c 1) ^ pop c 2 := by
  unfold Codes
  rw [Fintype.card_pi]
  change (∏ x, pop c (nextColor (c x))) = _
  rw [← Fintype.prod_fiberwise c (fun x => pop c (nextColor (c x)))]
  have e (i : Fin 3) :
      (∏ x : {x // c x = i}, pop c (nextColor (c x))) = pop c (nextColor i) ^ pop c i := by
    calc
      _ = ∏ _x : {x // c x = i}, pop c (nextColor i) := by
        apply Finset.prod_congr rfl
        intro x _
        rw [x.property]
      _ = _ := by simp [pop]
  simp only [e,Fin.prod_univ_three]
  rfl

abbrev Family (c : Colors V) := {t : Trees V // color t = c}
def encode (c : Colors V) (t : Family c) : Codes c :=
  fun x => ⟨up t.1.2 x,by simpa only [t.2] using (next_eq t.val x)⟩

lemma family_bound (c : Colors V) :
    Fintype.card (Family c) ≤ pop c 0 ^ pop c 0 * pop c 0 ^ pop c 1 * pop c 1 ^ pop c 2 := by
  rw [←codes_card]
  apply Fintype.card_le_of_injective (encode c)
  intro s t eq
  apply Subtype.ext
  apply Subtype.ext
  apply same_parent s.1.2 t.1.2 (center s.1.2) (center t.1.2)
  funext x
  exact congrArg Subtype.val (congrFun eq x)

end
end CoulombR3.Section3.Counting

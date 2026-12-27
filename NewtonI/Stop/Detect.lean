import NewtonI.Stop.Conditions
import CoulombR3.Section3.PlainExtrema

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open FirstEquality
variable {X Y I : Type} [MeasurableSpace X] [TopologicalSpace Y]
  {p q : X → Y → Prop} {f g : X → Y → ℝ}

/-- Positive continuous slack in the time variables, Borel in the sample. -/
def Detect (p : X → Y → Prop) :=
  ∃ f : X → Y → ℝ, (∀ x, Continuous (f x)) ∧
    (∀ y, Measurable (fun x => f x y)) ∧ ∀ x y, p x y ↔ 0 < f x y

namespace Detect

theorem congr (a : Detect p) (h : ∀ x y, p x y ↔ q x y) : Detect q := by
  rwa [show q = p from funext fun x => funext fun y => propext (h x y).symm]

theorem fixed {v : X → Prop} (h : MeasurableSet {x | v x}) :
    Detect (fun x (_ : Y) => v x) := by
  refine ⟨fun x _ => if v x then 1 else 0,fun _ => continuous_const,
    fun _ => Measurable.ite h measurable_const measurable_const,?_⟩
  intro x y
  by_cases z : v x <;> simp [z]

theorem constant (v : Prop) : Detect (fun (_ : X) (_ : Y) => v) := by
  apply fixed
  by_cases a : v <;> simp [a]

theorem lt (cf : ∀ x, Continuous (f x)) (cg : ∀ x, Continuous (g x))
    (mf : ∀ y, Measurable (fun x => f x y)) (mg : ∀ y, Measurable (fun x => g x y)) :
    Detect (fun x y => f x y < g x y) :=
  ⟨fun x y => g x y - f x y,fun x => (cg x).sub (cf x),
    fun y => (mg y).sub (mf y),fun _ _ => sub_pos.symm⟩

theorem and (a : Detect p) (b : Detect q) : Detect (fun x y => p x y ∧ q x y) := by
  obtain ⟨f,c,m,h⟩ := a
  obtain ⟨g,d,l,j⟩ := b
  exact ⟨fun x y => min (f x y) (g x y),fun x => (c x).min (d x),fun y => (m y).min (l y),
    fun x y => ((h x y).and (j x y)).trans lt_min_iff.symm⟩

theorem or (a : Detect p) (b : Detect q) : Detect (fun x y => p x y ∨ q x y) := by
  obtain ⟨f,c,m,h⟩ := a
  obtain ⟨g,d,l,j⟩ := b
  exact ⟨fun x y => max (f x y) (g x y),fun x => (c x).max (d x),fun y => (m y).max (l y),
    fun x y => ((h x y).or (j x y)).trans lt_max_iff.symm⟩

theorem imp {v : X → Prop} (h : MeasurableSet {x | v x}) (a : Detect p) :
    Detect (fun x y => v x → p x y) :=
  ((fixed (v:=fun x => ¬ v x) h.compl).or a).congr fun _ _ => imp_iff_not_or.symm

theorem given {v : Prop} (a : v → Detect p) : Detect (fun x y => v → p x y) := by
  by_cases h : v
  · exact (a h).congr fun _ _ => by simp [h]
  exact (constant True).congr fun _ _ => by simp [h]

theorem each {r : X → Y → I → Prop} (s : Finset I)
    (h : ∀ i ∈ s, Detect (fun x y => r x y i)) :
    Detect (fun x y => ∀ i ∈ s, r x y i) := by
  induction s using Finset.induction_on with
  | empty => exact (constant True).congr fun _ _ => by simp
  | @insert i s hi ih =>
    exact ((h i (by simp)).and (ih (fun j hj => h j (by simp [hj])))).congr
      fun _ _ => by simp

theorem all [Finite I] {r : X → Y → I → Prop}
    (h : ∀ i, Detect (fun x y => r x y i)) :
    Detect (fun x y => ∀ i, r x y i) := by
  let := Fintype.ofFinite I
  exact (each (r:=r) Finset.univ (fun i _ => h i)).congr fun _ _ => by simp

theorem interval {a b : ℝ} {r : X → Y → ℝ → Prop} (ab : a ≤ b)
    (h : Detect (fun x (y : Y × ℝ) => r x y.1 y.2)) :
    Detect (fun x y => ∀ s ∈ Icc a b, r x y s) := by
  obtain ⟨f,c,m,h⟩ := h
  let g (x : X) (y : Y) (z : ℝ) := f x (y,z)
  have cg (x : X) (y : Y) : Continuous (g x y) :=
    (c x).comp (continuous_const.prodMk continuous_id)
  refine ⟨fun x y => sInf (g x y '' Icc a b),fun x =>
    isCompact_Icc.continuous_sInf (f:=g x) (c x),?_,?_⟩
  · intro y
    have u : Measurable (fun x => minValue a b (g x y)) := by
      apply minValue_meas measurable_const measurable_const (fun _ => ab)
        (fun x => (cg x y).continuousOn)
      intro t mt _
      exact (measurable_uncurry_of_continuous_of_measurable
        (u:=fun z x => g x y z) (fun x => cg x y) (fun z => m (y,z))).comp
          (mt.prodMk measurable_id)
    convert u using 1
    funext x
    obtain ⟨t,ht,et,lt⟩ := isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr ab)
      (cg x y).continuousOn
    have p := (Pins.firstMin_spec ab (cg x y).continuousOn).1
    exact et.trans (le_antisymm (lt _ p.1) (p.2 t ht))
  intro x y
  obtain ⟨t,ht,et,lt⟩ := isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr ab)
    (cg x y).continuousOn
  dsimp only
  rw [et]
  exact ⟨fun h' => (h x (y,t)).mp (h' t ht),
    fun h' z hz => (h x (y,z)).mpr (h'.trans_le (lt z hz))⟩
end Detect


/-- Choose the first time with non-positive slack or the end of the
regular chart, whichever comes first. Ties at the end are retained. -/
theorem Detect.first {p : X → ℝ → Prop} {d : X → ℝ} (a : Detect p)
    (md : Measurable d) (hd : ∀ x, 0 ≤ d x) :
    ∃ τ : X → ℝ, Measurable τ ∧ ∀ x, τ x ∈ Icc 0 (d x) ∧
      (∀ u ∈ Ico 0 (τ x), p x u) ∧ (p x (τ x) → τ x = d x) := by
  obtain ⟨f,c,m,h⟩ := a
  let g := fun x t => max (0:ℝ) (min (d x - t) (f x t))
  have cg (x : X) : Continuous (g x) :=
    continuous_const.max ((continuous_const.sub continuous_id).min (c x))
  let τ := fun x => Pins.firstMin 0 (d x) (g x)
  refine ⟨τ,firstMin_meas measurable_const md hd (fun x => (cg x).continuousOn) ?_,?_⟩
  · intro t mt _
    have j : Measurable (fun x => f x (t x)) :=
      (measurable_uncurry_of_continuous_of_measurable (u:=fun y x => f x y) c m).comp
        (mt.prodMk measurable_id)
    exact measurable_const.max ((md.sub mt).min j)
  intro x
  have ok := Pins.firstMin_spec (hd x) (cg x).continuousOn
  have z : g x (τ x) ≤ 0 := (ok.1.2 _ (right_mem_Icc.mpr (hd x))).trans (by simp [g])
  refine ⟨ok.1.1,?_,?_⟩
  · intro u hu
    by_contra j
    have l : f x u ≤ 0 := le_of_not_gt (fun w => j ((h x u).mpr w))
    exact hu.2.not_ge (ok.2 ⟨⟨hu.1,hu.2.le.trans ok.1.1.2⟩,
      fun y _ => (max_le le_rfl ((min_le_right _ _).trans l)).trans (le_max_left _ _)⟩)
  intro b
  exact le_antisymm ok.1.1.2 (le_of_not_gt fun t => (lt_max_of_lt_right
    (lt_min (sub_pos.mpr t) ((h x _).mp b))).not_ge z)

end
end NewtonI.Stop


import CoulombR3.Section3.PinsTable
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Pins
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : X → ℝ} {f : X → ℝ → ℝ}

def clampAt (a b t : ℝ) := min (max t a) b

lemma clamp_mem {a b : ℝ} (v : a ≤ b) (t : ℝ) : clampAt a b t ∈ Icc a b :=
  ⟨le_min (le_max_right ..) v,min_le_right ..⟩
lemma clamp_on {a b t : ℝ} (m : t ∈ Icc a b) : clampAt a b t = t :=
  (congrArg (fun x => min x b) (max_eq_left m.1)).trans (min_eq_left m.2)

def minValue (a b : ℝ) (f : ℝ → ℝ) := f (firstMin a b f)

lemma minValue_meas (ma : Measurable a) (mb : Measurable b)
    (d : ∀ x, a x ≤ b x) (h : ∀ x, ContinuousOn (f x) (Icc (a x) (b x)))
    (l : ∀ t : X → ℝ, Measurable t → (∀ x, t x ∈ Icc (a x) (b x)) →
      Measurable fun x => f x (t x)) :
    Measurable (fun x => minValue (a x) (b x) (f x)) := by
  apply measurable_of_Iio
  intro u
  let g (z : ℚ) := fun x => clampAt (a x) (b x) z
  have e : (fun x => minValue (a x) (b x) (f x)) ⁻¹' Iio u =
      ⋃ z : ℚ, {x | f x (g z x) < u} := by
    ext x
    simp only [mem_preimage,mem_Iio,mem_iUnion,mem_ofPred]
    have m := (firstMin_spec (d x) (h x)).1
    constructor
    · intro t
      have c := (h x).comp_continuous (f:=clampAt (a x) (b x))
        (by unfold clampAt; fun_prop) (clamp_mem (d x))
      have y : ((f x ∘ clampAt (a x) (b x)) ⁻¹' Iio u).Nonempty := by
        refine ⟨firstMin (a x) (b x) (f x),?_⟩
        exact (show firstMin (a x) (b x) (f x) ∈ (f x ∘ clampAt (a x) (b x)) ⁻¹' Iio u by
          rw [mem_preimage,comp_apply,clamp_on m.1]; exact t)
      exact Rat.denseRange_cast.exists_mem_open (isOpen_Iio.preimage c) y
    rintro ⟨z,l⟩
    exact (m.2 _ (clamp_mem (d x) _)).trans_lt l
  rw [e]
  apply MeasurableSet.iUnion
  intro z
  exact measurableSet_lt (l (g z) ((measurable_const.max ma).min mb)
    (fun x => clamp_mem (d x) _)) measurable_const

theorem firstMin_meas (ma : Measurable a) (mb : Measurable b)
    (d : ∀ x, a x ≤ b x) (h : ∀ x, ContinuousOn (f x) (Icc (a x) (b x)))
    (l : ∀ t : X → ℝ, Measurable t → (∀ x, t x ∈ Icc (a x) (b x)) →
      Measurable fun x => f x (t x)) :
    Measurable (fun x => firstMin (a x) (b x) (f x)) := by
  apply measurable_of_Iic
  intro u
  let c x := clampAt (a x) (b x) u
  have v x : c x ∈ Icc (a x) (b x) := clamp_mem (d x) _
  have sub x : Icc (a x) (c x) ⊆ Icc (a x) (b x) := Icc_subset_Icc_right (v x).2
  have g x := (h x).mono (sub x)
  have e : (fun x => firstMin (a x) (b x) (f x)) ⁻¹' Iic u =
      {x | a x ≤ u} ∩ {x | minValue (a x) (c x) (f x) ≤ minValue (a x) (b x) (f x)} := by
    ext x
    have t := firstMin_spec (d x) (h x)
    have p := firstMin_spec (v x).1 (g x)
    constructor
    · intro m
      have r : firstMin (a x) (b x) (f x) ≤ u := m
      exact ⟨t.1.1.1.trans r,p.1.2 _ ⟨t.1.1.1,le_min (r.trans (le_max_left ..)) t.1.1.2⟩⟩
    rintro ⟨a₀,h₀⟩
    have m : firstMin (a x) (c x) (f x) ≤ u :=
      p.1.1.2.trans ((min_le_left ..).trans (max_le le_rfl a₀))
    exact le_trans (t.2 ⟨sub _ p.1.1,fun y w => le_trans h₀ (t.1.2 y w)⟩) m
  rw [e]
  exact (measurableSet_le ma measurable_const).inter (measurableSet_le
    (minValue_meas ma ((measurable_const.max ma).min mb) (fun x => (v x).1) g
      (fun t mt m => l t mt (fun x => sub x (m x)))) (minValue_meas ma mb d h l))

end
end CoulombR3.Section3.FirstEquality

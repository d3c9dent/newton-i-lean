import CoulombR3.Section3.StopDetect
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {T : ℝ} {f g : X → ℝ → ℝ} {a b : X → ℝ}
    {p q : X → ℝ → Prop}

structure First (p : ℝ → Prop) (T s : ℝ) : Prop where
  mem : s ∈ Icc 0 T
  before : ∀ t ∈ Ico 0 s, ¬p t
  hit : s = T ∨ p s

lemma Detect.first (h : Detect T p) (t : 0 ≤ T) :
    ∃ τ : X → ℝ, Measurable τ ∧ ∀ x, First (p x) T (τ x) := by
  obtain ⟨f,u,l⟩ := h
  let g x s := min (T-s) (max 0 (-f x s))
  have id : Gauge T (fun _ : X => fun s => s) :=
    ⟨fun _ => continuousOn_id,fun _ m _ => m⟩
  have c : Gauge T g := ((Gauge.const T).sub id).min ((Gauge.const 0).max u.neg)
  let τ x := Pins.firstMin 0 T (g x)
  refine ⟨τ,firstMin_meas measurable_const measurable_const (fun _ => t) c.time c.read,?_⟩
  intro x
  have a := Pins.firstMin_spec t (c.time x)
  have j := a.1.1
  have pos (s) (m : s ∈ Icc 0 T) : 0 ≤ g x s :=
    le_min (sub_nonneg.mpr m.2) (le_max_left ..)
  refine ⟨j,?_,?_⟩
  · intro s m v
    have d : s ∈ Icc 0 T := ⟨m.1,m.2.le.trans j.2⟩
    have b : g x s ≤ 0 := min_le_of_right_le (max_le le_rfl (neg_nonpos.mpr ((l _ _ d).mp v)))
    exact m.2.not_ge (a.2 ⟨d,fun y z => b.trans (pos y z)⟩)
  have z : g x (τ x) ≤ 0 :=
    (a.1.2 T ⟨t,le_rfl⟩).trans (min_le_of_left_le (sub_self T).le)
  rcases min_le_iff.mp z with e|e
  · exact Or.inl (le_antisymm j.2 (sub_nonpos.mp e))
  exact Or.inr ((l x _ j).mpr (neg_nonpos.mp ((le_max_right ..).trans e)))

end
end CoulombR3.Section3.Stop

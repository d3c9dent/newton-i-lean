import CoulombR3.Section3.StopRegular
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

structure Gauge (T : ℝ) (f : X → ℝ → ℝ) : Prop where
  time : ∀ x, ContinuousOn (f x) (Icc 0 T)
  read : ∀ t : X → ℝ, Measurable t → (∀ x, t x ∈ Icc 0 T) → Measurable fun x => f x (t x)

namespace Gauge

lemma fixed (h : Measurable a) : Gauge T fun x _ => a x :=
  ⟨fun _ => continuousOn_const,fun _ _ _ => h⟩
lemma const (c : ℝ) : Gauge T fun _ : X => fun _ => c := fixed measurable_const

lemma neg (h : Gauge T f) : Gauge T fun x t => -f x t :=
  ⟨fun _ => (h.time _).neg,fun t u v => (h.read t u v).neg⟩
lemma add (h : Gauge T f) (j : Gauge T g) : Gauge T fun x t => f x t + g x t :=
  ⟨fun _ => (h.time _).add (j.time _),fun t u v => (h.read t u v).add (j.read t u v)⟩
lemma sub (h : Gauge T f) (j : Gauge T g) : Gauge T fun x t => f x t - g x t :=
  ⟨fun _ => (h.time _).sub (j.time _),fun t u v => (h.read t u v).sub (j.read t u v)⟩
lemma mul (h : Gauge T f) (j : Gauge T g) : Gauge T fun x t => f x t * g x t :=
  ⟨fun _ => (h.time _).mul (j.time _),fun t u v => (h.read t u v).mul (j.read t u v)⟩
lemma min (h : Gauge T f) (j : Gauge T g) : Gauge T fun x t => Min.min (f x t) (g x t) :=
  ⟨fun _ => (h.time _).inf (j.time _),fun t u v => (h.read t u v).min (j.read t u v)⟩
lemma max (h : Gauge T f) (j : Gauge T g) : Gauge T fun x t => Max.max (f x t) (g x t) :=
  ⟨fun _ => (h.time _).sup (j.time _),fun t u v => (h.read t u v).max (j.read t u v)⟩

lemma sup {α : Type} [Countable α] {D : Finset α} (z : D.Nonempty) {u : α → X → ℝ → ℝ}
    (m : ∀ i ∈ D, Gauge T (u i)) :
    Gauge T fun x t => D.sup' z (fun i => u i x t) := by
  constructor
  · exact fun x => ContinuousOn.finset_sup'_apply (f:=fun i => u i x) z
      (fun i h => (m i h).time _)
  intro t a b
  apply measurable_of_Iic
  intro c
  exact (Known.each fun i h => Known.le ((m i h).read t a b) (measurable_const (a:=c))).congr
    (l:=fun x => D.sup' z (fun i => u i x (t x)) ≤ c) fun _ => (Finset.sup'_le_iff z _).symm

lemma inf {α : Type} [Countable α] {D : Finset α} (z : D.Nonempty) {u : α → X → ℝ → ℝ}
    (m : ∀ i ∈ D, Gauge T (u i)) :
    Gauge T fun x t => D.inf' z (fun i => u i x t) := by
  constructor
  · exact fun x => ContinuousOn.finset_inf'_apply (f:=fun i => u i x) z
      (fun i h => (m i h).time _)
  intro t a b
  apply measurable_of_Ici
  intro c
  exact (Known.each fun i h => Known.le (measurable_const (a:=c)) ((m i h).read t a b)).congr
    (l:=fun x => c ≤ D.inf' z (fun i => u i x (t x))) fun _ => (Finset.le_inf'_iff z _).symm
end Gauge

end
end CoulombR3.Section3.Stop

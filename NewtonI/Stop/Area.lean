import NewtonI.Stop.Chart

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

open Pair Weights Passage FirstEquality
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {q : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}

def Section (E : X → Set ℝ) : Prop := MeasurableSet {p : X × ℝ | p.2 ∈ E p.1}

variable {E F : X → Set ℝ}

lemma Section.fixed {J : Set ℝ} (s : MeasurableSet J) : Section (fun _ : X => J) :=
  measurable_snd s

lemma Section.mem (h : Section E) (x : X) : MeasurableSet (E x) :=
  by
    unfold Section at h
    have w := h.preimage ((measurable_const (a:=x)).prodMk (measurable_id' (α:=ℝ)))
    exact w

lemma Section.inter (h : Section E) (u : Section F) : Section (fun x => E x ∩ F x) :=
  MeasurableSet.inter h u

lemma Section.closed {f g : X → ℝ} (a : Measurable f) (b : Measurable g) :
    Section (fun x => Icc (f x) (g x)) :=
  (measurableSet_le (a.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (b.comp measurable_fst))

lemma Section.right {f g : X → ℝ} (a : Measurable f) (b : Measurable g) :
    Section (fun x => Ioc (f x) (g x)) :=
  (measurableSet_lt (a.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (b.comp measurable_fst))

lemma Section.vol (h : Section E) : Measurable (fun x => volume.real (E x)) :=
  (measurable_measure_prodMk_left (ν:=volume) h).ennreal_toReal

lemma Section.meas_int {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
    {f g : X → ℝ → V} (h : Section E)
    (m : Measurable (fun p : X × ℝ => g p.1 p.2))
    (a : ∀ x, EqOn (f x) (g x) (E x)) : Measurable (fun x => ∫ t in E x, f x t) := by
  let U := {p : X × ℝ | p.2 ∈ E p.1}
  have eq : (fun x => ∫ t in E x, f x t) = fun x => ∫ t, U.indicator
      (fun p => g p.1 p.2) (x,t) := by
    funext x
    rw [setIntegral_congr_fun (h.mem x) (a x),← integral_indicator (h.mem x)]
    congr 1
  rw [eq]
  exact ((m.indicator h).stronglyMeasurable.integral_prod_right').measurable

lemma Known.integrate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
    {f : X → ℝ → V} (_b : Known R q α₀) (s : Section E)
    (j : ∀ x, E x ⊆ (R x).P.J)
    (m : Measurable (fun p : X × ℝ => f p.1 ((R p.1).liveTime p.2))) :
    Measurable (fun x => ∫ t in E x, f x t) := by
  apply Section.meas_int (g:=fun x t => f x ((R x).liveTime t)) s m
  intro x t ht
  exact congrArg _ ((R x).live_eq (j x ht)).symm

lemma Known.density {D : ∀ x, Weights.Density (R x).P.s ((R x).G.path e).d}
    (b : Known R q α₀) (s : Section E)
    (md : Measurable (fun x => ((R x).G.path e).d))
    (mi : Measurable (fun x => (D x).init))
    (mf : Measurable (fun p : X × ℝ => (D p.1).f ((R p.1).liveTime p.2))) :
    Measurable (fun x => (D x).μ.real (E x)) := by
  simp_rw [fun x => (D x).apply (s.mem x) ((R x).G.path e).dd]
  exact ((mi.div md).mul (s.inter (Section.closed md.neg measurable_const)).vol).add
    (b.integrate (f:=fun x => (D x).f) (s.inter (Section.right measurable_const b.clock))
      (fun _ _ h => Ioc_subset_Icc_self h.2) mf)

end
end NewtonI.Stop


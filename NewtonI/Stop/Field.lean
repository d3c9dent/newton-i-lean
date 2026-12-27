import NewtonI.Stop.Rates
import NewtonI.Stop.Masked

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

variable (b : Known R q α₀)
namespace Known
include b

lemma mask (i j : Fin A.n) : Measurable (fun x => (R x).maskAt i j) := by
  have h : Measurable (fun x => (R x).w i j) := by
    by_cases l : i ≠ j
    · simp only [Trial.w,Mask.value _ l]
      exact b.weight _
    simp only [Trial.w,Mask.weight,dif_neg l]
    exact measurable_const
  unfold maskAt Mask.ξ Trial.F
  simp_rw [b.settings]
  exact (ramp_cont (q.F A.n / 2) (q.F A.n)).measurable.comp h

lemma force (i j : Fin A.n) (m : Measurable τ) (t : ∀ x, τ x ∈ (R x).P.J) :
    Measurable (fun x => (R x).P.force i j (τ x)) := by
  have c := b.read m t
  exact (measurable_const (a:=-((A.n:ℝ)⁻¹))).smul (measurable_coulombK.comp
    (((measurable_pi_apply i).comp c).fst.sub ((measurable_pi_apply j).comp c).fst))

lemma electric (i : Fin A.n) (m : Measurable τ) (t : ∀ x, τ x ∈ (R x).P.J) :
    Measurable (fun x => (R x).P.E i (τ x)) := by
  have v := m.prodMk (((measurable_pi_apply i).comp (b.read m t)).fst)
  have w (x : X) : (τ x,(R x).P.X i (τ x)) ∈ A.I ×ˢ (univ : Set R3) :=
    ⟨(R x).P.full (t x),mem_univ _⟩
  have u : Measurable (fun x => (⟨(τ x,(R x).P.X i (τ x)),w x⟩ : A.I ×ˢ (univ : Set R3))) :=
    v.subtype_mk
  exact A.D.B.hE_cont.restrict.measurable.comp u

lemma smooth (i : Fin A.n) (m : Measurable τ) (t : ∀ x, τ x ∈ (R x).P.J) :
    Measurable (fun x => (R x).P.smooth i ((R x).maskAt i) (τ x)) := by
  let f (x : X) (u : ℝ) := (∑ j, (1-(R x).maskAt i j) • (R x).P.force i j u) - (R x).P.E i u
  have eq (x : X) : (R x).P.smooth i ((R x).maskAt i) (τ x) = ∫ u in Ioc 0 (τ x), f x u :=
    intervalIntegral.integral_of_le (t x).1
  rw [funext eq]
  apply b.integrate (f:=f) (Section.right measurable_const m)
    (fun x _ h => ⟨h.1.le,h.2.trans (t x).2⟩)
  have v := b.comp (measurable_fst (β:=ℝ))
  have s (p : X × ℝ) := (R p.1).liveTime_mem p.2
  have l := v.live measurable_snd
  exact (Finset.measurable_sum Finset.univ fun j _ =>
    ((measurable_const (a:=(1:ℝ))).sub (v.mask i j)).smul (v.force i j l s)).sub (v.electric i l s)

lemma field (i : Fin A.n) (t : ℝ) :
    Measurable (fun x => fieldMargin (R x) i t) := by
  have m := b.live (measurable_const (a:=t))
  have c : Continuous (allowance A.n q.γ q.C₁) := by unfold allowance varrho; fun_prop
  unfold fieldMargin
  simp_rw [b.settings]
  exact (b.smooth i m (fun x => (R x).liveTime_mem t)).norm.sub (c.measurable.comp m)

lemma impulse (e : Edge A.n) :
    Measurable (fun x => (R x).P.I e.l e.r) := by
  let f (x : X) := impulseDensity (A.n:ℝ)⁻¹ ((R x).P.y e.l e.r)
  have eq (x : X) : (R x).P.I e.l e.r = ∫ u in Ioc 0 (R x).P.s, f x u :=
    intervalIntegral.integral_of_le (R x).P.origin
  rw [funext eq]
  have v := b.comp (measurable_fst (β:=ℝ))
  exact b.integrate (f:=f) (Section.right measurable_const b.clock)
    (fun _ => Ioc_subset_Icc_self) ((measurable_const (a:=(A.n:ℝ)⁻¹)).mul
      ((v.radius e.l e.r (v.live measurable_snd) (fun p => (R p.1).liveTime_mem p.2)).pow_const 2).inv)

lemma cost (C₀ : ℝ) : Measurable (fun x => sumCost (R x) C₀) := by
  unfold sumCost
  refine Finset.measurable_sum (f:=fun e x => (R x).penalty C₀ e) Finset.univ ?_
  intro e _
  unfold penalty
  simp_rw [b.settings]
  exact Measurable.ite (measurableSet_le (measurable_const (a:=(A.n:ℝ)^(-q.c))) (b.scale e))
    (measurable_const.max ((b.depth e).div_const C₀).log) measurable_const
end Known

end
end NewtonI.Stop

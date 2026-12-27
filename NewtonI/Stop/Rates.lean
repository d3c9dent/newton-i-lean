import NewtonI.Stop.Values
import NewtonI.Stop.Area

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 260000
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

omit b in
lemma profile_eq (P : Trial A) (e : Edge A.n) (t : ℝ) :
    (P.G.extra e).B t = ∑ f ∈ e.neighbors, if P.P.tiny f then
      A.Ω (Binary.select f.l f.r P.P.x) t ^ 2 else 0 := by
  change (∑ f ∈ (P.P.adjacentBinary e).attach,
    (P.P.profile P.init e f).Ω t ^ 2) = _
  simp_rw [P.P.profile_eq]
  rw [← Finset.sum_filter]
  exact Finset.sum_attach (P.P.adjacentBinary e)
    (fun f => A.Ω (Binary.select f.l f.r P.P.x) t ^ 2)

omit b in
lemma evaluate {V : Type} [MeasurableSpace V] {H : V → ℝ → ℝ} {z : X → V}
    (I : Set ℝ) (g : Measurable (fun p : I × V => H p.2 p.1)) (m : Measurable τ)
    (u : ∀ x, τ x ∈ I) (l : Measurable z) :
    Measurable (fun x => H (z x) (τ x)) := by
  have v : Measurable (fun x => (⟨τ x,u x⟩ : I)) := m.subtype_mk
  exact g.comp (v.prodMk l)

lemma omega_read (f : Edge A.n) (m : Measurable τ) (t : ∀ x, τ x ∈ (R x).P.J) :
    Measurable (fun x => A.Ω (Binary.select f.l f.r (R x).P.x) (τ x)) := by
  have j : Measurable (Binary.select f.l f.r) := by unfold Binary.select; fun_prop
  exact evaluate (H:=A.Ω) A.I A.omega_meas m (fun x => (R x).P.full (t x)) (j.comp b.origin)

lemma profile (e : Edge A.n) (m : Measurable τ) (t : ∀ x, τ x ∈ (R x).P.J) :
    Measurable (fun x => ((R x).G.extra e).B (τ x)) := by
  simp_rw [profile_eq]
  apply Finset.measurable_sum
  intro f _
  exact Measurable.ite (b.tiny f) ((b.omega_read f m t).pow_const 2)
    (measurable_const (a:=(0:ℝ)))

lemma rawMass (e : Edge A.n) :
    Measurable (fun x => ((R x).G.path e).raw.pos) := by
  have j (x : X) := intervalIntegral.integral_of_le (μ:=volume)
    (f:=((R x).G.path e).raw.f) (R x).P.origin
  change Measurable (fun x => ∫ t in (0:ℝ)..(R x).P.s, ((R x).G.path e).raw.f t)
  simp_rw [j]
  have w := b.comp (measurable_fst (β:=ℝ))
  exact b.integrate (f:=fun x => ((R x).G.path e).raw.f)
    (Section.right measurable_const b.clock) (fun _ => Ioc_subset_Icc_self)
    (w.rawRate e (w.live measurable_snd) (fun p => (R p.1).liveTime_mem _))

lemma multiplier (e : Edge A.n) :
    Measurable (fun x => ((R x).G.extra e).Λ) := by
  change Measurable (fun x => ((R x).G.path e).multiplier A.b (R x).q.c (R x).q.D)
  simp_rw [b.settings]
  have s : MeasurableSet {x | ((R x).G.path e).slow A.b q.c} :=
    (measurableSet_lt (measurable_const (a:=Pair.scale A.n * A.b)) (b.scale e)).inter
      (measurableSet_lt (b.scale e) (measurable_const (a:=(A.n:ℝ)^(-q.c))))
  have g : Measurable (fun x => ((R x).G.path e).ψ ((R x).G.path e).raw.pos) :=
    (ramp_cont ((A.n:ℝ)^(0.06:ℝ)) ((A.n:ℝ)^(0.08:ℝ))).measurable.comp (b.rawMass e)
  unfold Pulse.multiplier
  exact Measurable.ite s ((measurable_const (a:=(1:ℝ))).add
    ((measurable_const (a:=(A.n:ℝ)^q.D)).mul g)) (measurable_const (a:=(1:ℝ)))

lemma omega (e : Edge A.n) {E : X → Set ℝ} (s : Section E) :
    Measurable (fun x => ((R x).G.μ e).real (E x)) := by
  have w := b.comp (measurable_fst (β:=ℝ))
  have j := w.live measurable_snd
  have l (p : X × ℝ) := (R p.1).liveTime_mem p.2
  exact b.density (D:=fun x => ((R x).G.extra e).ω) s (b.delay e)
    ((b.multiplier e).mul ((b.start e).div (b.normalization e)))
    (((w.multiplier e).mul (w.rawRate e j l)).add
      (((w.profile e j l).mul (w.dBase e j l)).div (w.normalization e)))

lemma star (e : Edge A.n) {E : X → Set ℝ} (s : Section E) :
    Measurable (fun x => ((R x).G.path e).dStar.μ.real (E x)) := by
  have w := b.comp (measurable_fst (β:=ℝ))
  exact b.density (D:=fun x => ((R x).G.path e).dStar) s (b.delay e)
    ((b.start e).mul (b.scale e))
    (w.dBase e (w.live measurable_snd) (fun p => (R p.1).liveTime_mem _))

lemma weight (e : Edge A.n) : Measurable (fun x => (R x).G.w e) :=
  b.omega e (Section.fixed MeasurableSet.univ)

lemma shell (e : Edge A.n) (j : ℕ) : Section (fun x => ((R x).G.path e).shell j) := by
  have w := b.comp (measurable_fst (β:=ℝ))
  have m := w.speed e.l e.r (w.live measurable_snd) (fun p => (R p.1).liveTime_mem _)
  unfold Section Pulse.shell Pulse.clip
  simp_rw [max_comm _ (0:ℝ)]
  exact (measurableSet_lt (measurable_const (a:=dyad j/2)) m).inter
    (measurableSet_le m (measurable_const (a:=dyad j)))
end Known

end
end NewtonI.Stop




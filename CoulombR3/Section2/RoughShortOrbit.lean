import CoulombR3.Section2.RoughShortHardFlow
import CoulombR3.Section2.RoughRotation

open Set MeasureTheory
open scoped ENNReal

namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 1600000 in
/-- Average the hard-pin test on each rotation orbit. The launch time,
smooth path, target and allowed launch velocities can depend on the
frozen representative of that orbit. -/
theorem rough_hard_orbit_hit {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace X]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (ν : Measure X) [IsFiniteMeasure ν]
    (A : G → R3 → R3) (act : G × X → X) (hact : Measurable act)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g,x)) ν ν)
    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    (kick : X → R3) (hOrb : ∀ x, Measurable (fun g => A g (kick x)))
    {R₀ D p c W : ℝ} (hR₀ : 0 < R₀)
    (hp : 0 < p) (hpD : p ≤ D) (hc : 0 < c) (hW : 0 ≤ W)
    {E : Set X} (hE : MeasurableSet E) (good : Set X)
    (hR : ∀ x ∈ good, R₀ ≤ ‖kick x‖)
    (τ : X → ℝ) (S : X → Set R3) (I : X → Set ℝ)
    (path : X → R3 → ℝ → R3) (target : X → ℝ → R3)
    (hexp : ∀ x ∈ good, ∀ u v : R3, ∀ t ∈ I x,
      c * |t - τ x| * ‖u-v‖ ≤ ‖path x u t - path x v t‖)
    (hpath : ∀ x ∈ good, ∀ u ∈ S x, ∀ t ∈ I x, ∀ r ∈ I x,
      ‖path x u t - path x u r‖ ≤ W * |t-r|)
    (htarget : ∀ x ∈ good, ∀ t ∈ I x, ∀ r ∈ I x,
      ‖target x t - target x r‖ ≤ W * |t-r|)
    (hhit : ∀ g x, act (g,x) ∈ E →
      x ∈ good ∧ A g (kick x) ∈ S x ∧
        ∃ t ∈ I x, D ≤ |t - τ x| ∧ ‖path x (A g (kick x)) t - target x t‖ ≤ p) :
    ν E ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/c)^2 * (p/D)) * ν univ := by
  apply roughRotation_average rot ν act hact hinv hE
  intro x
  by_cases hx : x ∈ good
  · let orbit (g : G) := A g (kick x)
    let μ := Measure.map orbit rot
    have hμ : MeasurePreserving orbit rot μ := ⟨hOrb x,rfl⟩
    let : IsProbabilityMeasure μ := ⟨by rw [← hμ.map_eq,Measure.map_apply (hOrb x) MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
    obtain ⟨hs,hball⟩ := roughRotation_orbit rot A hmul hiso hzero htrans (kick x) (hOrb x)
    let hit := {u | u ∈ S x ∧ ∃ t ∈ I x, D ≤ |t - τ x| ∧ ‖path x u t - target x t‖ ≤ p}
    have hpre : rot {g | act (g,x) ∈ E} ≤ μ hit :=
      (measure_mono (fun g hg => (hhit g x hg).2)).trans (hμ.measure_preimage_le hit)
    have hcap := roughSphere_ball (hR₀.trans_le (hR x hx)) hs hball
    have hhit' := later_encounter_measure_restricted_le (μ := μ)
      (A := 1024 * μ.real univ / ‖kick x‖^2)
      (by positivity [measureReal_nonneg (μ := μ) (s := univ)])
      (fun u _ hr => hcap u hr) hp hpD hc hW (hexp x hx) (hpath x hx) (htarget x hx)
    refine hpre.trans (hhit'.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [Measure.real,measure_univ,ENNReal.toReal_one,mul_one]
    have hRR := pow_le_pow_left₀ hR₀.le (hR x hx) 2
    have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1024 by norm_num)
      (sq_pos_of_pos hR₀) hRR
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (sq_nonneg _))
      (div_nonneg hp.le (hp.le.trans hpD))
  · have hnone : {g | act (g,x) ∈ E} = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun g hg => hx (hhit g x hg).1)
    rw [hnone, measure_empty]
    exact bot_le

set_option maxHeartbeats 2200000 in
/-- The actual same-side hard terminal comparison goes directly into
the Haar-averaged hit estimate. The selected pin time stays fixed on
each orbit, and the incoming phase is the phase at the predecessor. -/
theorem rough_hard_terminal_pin_orbit {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (ν : Measure RoughPin) [IsFiniteMeasure ν]
    (A : G → R3 → R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g,x)) ν ν)
    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    (s τ : RoughPin → Icc (-Tbar) T) (j : RoughPin → ℝ) (q : RoughPin → PhasePoint)
    (force : RoughPin → ℝ → R3) (hi : ∀ pin, IntegrableOn (force pin) (Icc (-Tbar) T))
    (kick : RoughPin → R3) (hOrb : ∀ x, Measurable (fun g => A g (kick x)))
    {R₀ D p W H K : ℝ} (hR₀ : 0 < R₀) (hp : 0 < p) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hW : 0 ≤ W)
    {E : Set RoughPin} (hE : MeasurableSet E) (good : Set RoughPin)
    (hR : ∀ x ∈ good, R₀ ≤ ‖kick x‖)
    (S : RoughPin → Set R3) (I : RoughPin → Set ℝ) (hI : ∀ x, I x ⊆ Icc (-Tbar) T)
    (target : RoughPin → ℝ → R3) (hZ : ∀ x ∈ good, ∀ t ∈ I x, ∀ r ∈ I x,
      ‖target x t - target x r‖ ≤ W * |t-r|)
    (hdata : ∀ g x, act (g,x) ∈ E →
      x ∈ good ∧ A g (kick x) ∈ S x ∧
      let y := act (g,x)
      (∫ u in Icc (-Tbar) T, ‖force y u‖) ≤ K ∧
      (∫ u in {u ∈ Icc (-Tbar) T | H ≤ |u - τ x|}, ‖force y u‖) ≤ K*H ∧
      ‖y.2.1‖ ≤ p ∧
      A g (kick x) = y.2.2 + (2 : ℝ) • ∫ r in (τ x : ℝ)..j x, force y r ∧
      ∃ t ∈ I x, D ≤ |t - τ x| ∧
        ((j x = (τ x : ℝ) + H ∧ j x ≤ s x ∧ j x ≤ t) ∨
          (j x = (τ x : ℝ) - H ∧ (s x : ℝ) ≤ j x ∧ t ≤ j x)) ∧
        let hf : IntegrableOn (fun t => -force y t) (Icc (-Tbar) T) := (hi y).neg
        let entry := (B.flow (s x).property hf).atPhase (q x) (τ x)
        ‖((B.flow (τ x).property (hi y)).atPhase (entry + y.2) t).1 - target x t‖ ≤ p) :
    let hz : IntegrableOn (0 : ℝ → R3) (Icc (-Tbar) T) := integrableOn_zero
    let launch (x : RoughPin) := (B.flow (s x).property hz).atPhase (q x) (τ x)
    let F (x : RoughPin) (u : R3) := (B.flow (τ x).property hz).atPhase
      ((launch x).1,(launch x).2+u)
    let C := T - (-Tbar)
    let L := Real.exp (C * (1 + B.lip))
    let η := p + (((K*H + K*H*(C+2))*L + p + K*H*(C+2))*L + K*H)
    η ≤ D →
    (∀ x ∈ good, ∀ u ∈ S x, ∀ t ∈ Icc (-Tbar) T, ‖(F x u t).2‖ ≤ W) →
    ν E ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/(14/15))^2 * (η/D)) * ν univ := by
  intro hz launch F C L η hηD hSpeed
  have hη : 0 < η := by
    dsimp [η,L,C]
    have hC : 0 ≤ T - -Tbar := sub_nonneg.mpr (h0.1.trans h0.2)
    positivity
  refine rough_hard_orbit_hit rot ν A act hact hinv hmul hiso hzero htrans kick hOrb
    hR₀ hη hηD (show (0 : ℝ) < 14/15 by norm_num) hW hE good hR
    (fun x => (τ x : ℝ)) S I (fun x u t => (F x u t).1) target ?_ ?_ hZ ?_
  · intro x _ u v t ht
    have h := Hf.single_leg (τ x).property (hI x ht) hz (launch x).1 ((launch x).2+u) ((launch x).2+v)
    simpa only [F,add_sub_add_left_eq_sub] using h
  · intro x hx u hu t ht r hr
    have he (a : ℝ) (ha : a ∈ Icc (-Tbar) T) :
        (B.flow h0 hz).atPhase (F x u 0) a = F x u a :=
      B.flow_restart (τ x).property h0 ha hz _
    have h := B.position_speed h0 hz (F x u 0)
      (fun a ha => by rw [he a ha]; exact hSpeed x hx u hu a ha) ⟨t,hI x ht⟩ ⟨r,hI x hr⟩
    change ‖((B.flow h0 hz).atPhase (F x u 0) t).1 -
      ((B.flow h0 hz).atPhase (F x u 0) r).1‖ ≤ _ at h
    rwa [he t (hI x ht),he r (hI x hr)] at h
  · intro g x hx
    obtain ⟨hGood,hS,hForce,hTail,hPos,hKick,t,ht,hDist,hSide,hHit⟩ := hdata g x hx
    refine ⟨hGood,hS,t,ht,hDist,?_⟩
    have hh := B.hard_terminal_hit_transfer hH hp.le hK (s x).property (hI x ht) (τ x).property
      hSide (hi (act (g,x))) hForce hTail (q x) (act (g,x)).2.1 (act (g,x)).2.2
      (target x t) hPos hHit
    rw [hKick]
    exact hh

end CoulombR3.Section2

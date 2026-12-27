-- Adapted from CoulombR3/Section3/SpreadHit.lean for Newton-I §8.7.
import NewtonI.Spread.Stable
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} [Short B] {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

variable {o u v y : V} {tree : D.IsTree} {z : PhasePoint} {t : I → ℝ} {s₀ : ℝ}
    {x : I → PhasePoint} {a₀ : I ≃ {y : V // y ≠ o}}



variable {c J₀ H : ℝ} {ρ : I → RoughPin → ℝ≥0∞} {k₁ : ℕ}
    {len : 2 ≤ D.dist u v}

variable {E d U s' r m : ℝ}
namespace Layout
variable {h : Layout D I} {y₀ : Config I}

def series (h : Layout D I) (u v : V) (y : Config I) (s : ℝ) :=
  h.extend u v (fun i => (y.1 i).1) s

structure Hit (h : Layout D I) (u v : V) (len : 2 ≤ D.dist u v) (B : Coarse.Kit)
    (L : RoughSpatialField) (E R d a b : ℝ) (y : Config I) (s : ℝ) : Prop where
  active : (roundTrip h.tree u v len).active B d (h.series u v y s)
  compact : h.initial B L y ∈ boxPhase R V
  meet : move B L s (h.initial B L y u) - move B L s (h.initial B L y v) ∈ box (E*a) (E*b)

namespace Hit
variable (r₀ : h.Hit u v len B L E R d a b y₀ s')
include r₀

lemma inside : s' ∈ B.interval := by
  have m := r₀.active.1 u
  rwa [series,extend_root] at m

lemma allowed {t' : ℝ} (pd : 0 < d) (g : 6 ≤ C) (l : t' ∈ B.interval) (s : |t'-s'| ≤ d/4) :
    (roundTrip h.tree u v len).ok B C (d/2) (h.series u v y₀ t') := by
  apply Loop.stable _ r₀.active g pd
  · intro i
    by_cases y : i = u
    · simpa [series,y,extend_root] using l
    simpa [series,extend,y] using r₀.active.1 i
  intro i
  by_cases y : i = u
  · simpa [series,y,extend_root] using s
  simp [series,extend,y]; positivity

lemma large (pd : 0 < d) (g : 6 ≤ C) (e : E ≤ C) (ap : 0 < a) (bp : 0 < b) :
    h.probe u v len B L C R (d/2) a b y₀ s' = ENNReal.ofReal ((a^3*b)⁻¹) := by
  have m := r₀.allowed pd g r₀.inside (by simp; positivity)
  obtain ⟨x,y⟩ := box_mem.mp r₀.meet
  have l := box_mem.mpr ⟨x.trans (mul_le_mul_of_nonneg_right e ap.le),
    y.trans (mul_le_mul_of_nonneg_right e bp.le)⟩
  unfold series at m
  simp only [probe]
  rw [ite_eq_left (And.intro m r₀.compact),alongEdge,atom,indicator_of_mem l]

lemma small (pd : 0 < d) (g : 6 ≤ C) (e : 1 ≤ E) (e' : widen B L E ≤ C)
    (ap : 0 < a) (bp : 0 < b) (ad : a ≤ d*b) :
    ∃ t, ∀ x ∈ Icc t (t+a/(4*b)),
      h.probe u v len B L C R (d/2) a b y₀ x = ENNReal.ofReal ((a^3*b)⁻¹) := by
  have w : a/(4*b) ≤ d/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨t,l⟩ := subwindow r₀.inside (show 0 ≤ a/(4*b) by positivity)
    (by linarith [(r₀.active |> Loop.short _).1])
  refine ⟨t,fun x hx => ?_⟩
  have o := r₀.allowed pd g (l x hx).1 ((l x hx).2.trans w)
  have a' : a ≤ 2*b := ad.trans (mul_le_mul_of_nonneg_right
    (by linarith [(r₀.active |> Loop.short _).2]) bp.le)
  have n := persists r₀.inside (l x hx).1 e ap bp a' e' r₀.meet (l x hx).2
  unfold series at o
  simp only [probe]
  rw [ite_eq_left (And.intro o r₀.compact),alongEdge,atom,indicator_of_mem n]
end Hit
end Layout

end
end NewtonI.Spread

import CoulombR3.Section3.SpeedTransport
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}

variable {D₁ : ℝ} {f : V → Fin n}

def scaleMax (r : Coordinates.Range) (B : ExtendedBackground) := 2*sizeR r B+B.L0

lemma bounded_unpaid (x : w.Prefixes B A P) (a : Kick.Field B L)
    (bd : ∀ t ∈ Icc 0 P.t₁, ‖history P t i₀‖ ≤ sizeR w B) :
    Bound B P i₀ (scaleMax w B) := by
  have fit := (prefix_info x.first).2.2.2
  have z : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,(physical x.first).nn⟩
  intro s hs
  have hv (t) (ht : t ∈ Icc 0 P.t₁) : ‖P.v i₀ t‖ ≤ sizeR w B :=
    (norm_snd_le (history P t i₀)).trans (bd _ ht)
  have c : |s-0| ≤ 1 := by
    rw [sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans (fit.trans B.hT_le_one)
  refine (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans ?_) ?_)
  · rw [two_mul]; exact add_le_add (hv s hs) (hv _ z)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans
    (mul_le_of_le_one_right B.hL0 c)
  intro u hu
  have h := uIcc_subset_Icc z hs (uIoc_subset_uIcc hu)
  rw [fieldAt,←a.pos _ ⟨h.1,h.2.trans fit⟩,←a.bound]
  exact L.value_bound _ _

def totalError (B : ExtendedBackground) (l : ℕ) (W D₁ : ℝ) :=
  2*(8*amp B)^l*(W+D₁)

theorem AccuratePins.compare (u : AccuratePins B P f tree o p D₁) (bd : 0 ≤ D₁)
    (x : r.Prefixes B A P) (a : Kick.Field B L) (h : ∀ y, Bound B P (f y) W)
    (hs : s ∈ Icc 0 P.t₁) (init : z = history P s (f o)) (small : Fintype.card V ≤ l)
    (y : V) (t : ℝ) (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖actual P (f y) t - atTime B L tree o p s z y t‖ ≤ totalError B l W D₁ := by
  have ph := physical x.first
  have m : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 ph.nn⟩
  let Y := ray B L p tree o s z y
  have k := u.error bd x a h hs init y _ m
  have sub : t ∈ Kick.span B := ⟨ht.1,ht.2.trans (prefix_info x.first).2.2.2⟩
  have low : -1 ≤ t := (neg_le_neg (B.hTbar_le.trans B.hT_le_one)).trans ht.1
  change ‖actual P (f y) t - Kick.path Y t‖ ≤ _
  rw [free_leg Y a sub,actual,←cast_sub]
  refine (cast_one low _).trans ?_
  rw [totalError,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have e : ‖history P (pin t) (f y) - Kick.path Y (pin t)‖ ≤ Kick.delta P (f y) Y (pin t) :=
    max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (e.trans k).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [amp_one B]) ((path_short tree o y).trans_le small))
    (add_nonneg ((h o).nonneg ph) bd))

end
end CoulombR3.Section3.VelocityTest

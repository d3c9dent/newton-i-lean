import CoulombR3.Section3.ChordCover
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable {H₁ Q : ℝ} (f₁ : Rates B W C H₁ n) {i j : Fin n}

lemma bound_q (p : floorV n ≤ 1) (v : floorV n/4 ≤ ‖P.vRel i j t‖) :
    floorV n/4 ≤ P.qScale i j t := by
  unfold GroupSystem.qScale
  exact le_min (by linarith) (by
    have d : 0 ≤ P.r i j t := norm_nonneg _
    linarith [inv_nonneg.mpr (Real.sqrt_nonneg (P.N*P.r i j t))])

lemma bound_dist (p : 0 < floorV n) (q : floorV n/4 ≤ P.qScale i j t)
    (b : 8*(P.r i j t*P.qScale i j t) ≤ thin n*floorV n) :
    P.r i j t ≤ thin n/2 := by
  apply le_of_mul_le_mul_right _ p
  linarith only [mul_le_mul_of_nonneg_left q
    (show 0 ≤ P.r i j t from norm_nonneg _),b]

include f₁ in
lemma wire (speed : floorV n < ‖z.2‖) (gap₁ : gap n < |s|)
    (time : -P.pulseInitialWindow i j B.Tbar ≤ s)
    (err : ‖z-segment P i j s‖ ≤ 2*primary n)
    (b : P.r i j (pin s)*P.qScale i j (pin s) ≤ (n:ℝ)^(-1/2+1/100+alpha0/2)) :
    0 ≤ s ∧ ‖z.1‖ ≤ thin n := by
  obtain ⟨a,u,v,w,q,e,d⟩ := small_scale f₁.pn
  have st : thin n ≤ gap n ^ 2 := u.trans (v.trans w)
  have h : ‖z.2 - P.vRel i j (pin s)‖ ≤ 2*primary n :=
    (norm_snd_le _).trans err
  have y := (norm_le_norm_sub_add z.2 (P.vRel i j (pin s))).trans
    (add_le_add h le_rfl)
  have g := bound_q d (show floorV n/4 ≤ ‖P.vRel i j (pin s)‖ by
    linarith only [y,speed,f₁.primary,st,q,e,a])
  have z₁ := bound_dist f₁.high.1 g (by linarith only [b,f₁.point])
  have r₀ : 0 ≤ s := by
    by_contra! m
    rw [pin,max_eq_right m.le] at z₁ g
    rw [abs_of_neg m] at gap₁
    have l : gap n < P.r i j 0 / P.qScale i j 0 :=
      (gap₁.trans_le (neg_le.mp time)).trans_le (min_le_right ..)
    have l' := (lt_div_iff₀ (by linarith only [g,f₁.high.1] :
      0 < P.qScale i j 0)).mp l
    have c : gap n*gap n ≤ gap n*P.qScale i j 0 :=
      mul_le_mul_of_nonneg_left (by linarith only [f₁.fast_enough,g]) f₁.high.2.1.le
    linarith only [c,l',z₁,st,a]
  have i₁ : (segment P i j s).1 = P.x i (pin s) - P.x j (pin s) := by
    simp [Restoration.segment,castPin,min_eq_right r₀,history]
  have h₁ := (norm_le_norm_sub_add z.1 (segment P i j s).1).trans
    (add_le_add ((norm_fst_le (z-segment P i j s)).trans err) le_rfl)
  rw [i₁] at h₁
  change ‖P.x i (pin s)-P.x j (pin s)‖ ≤ _ at z₁
  exact ⟨r₀,by linarith only [z₁,h₁,f₁.primary]⟩
end Pivot

end
end CoulombR3.Section3.OneChord

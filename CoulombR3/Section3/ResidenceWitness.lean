import CoulombR3.Section3.ResidenceLayer
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

def near (B : ExtendedBackground) (P : GroupSystem n) (i : Fin n) (X : ℝ → PhasePoint)
    (E : ℝ) := ∀ t ∈ Icc (-B.Tbar) P.t₁, ‖X t - actual P i t‖ ≤ E

lemma near.weaken (h : near B P i X E) (m : E ≤ W) : near B P i X W :=
  fun t a => (h t a).trans m

lemma near.pair (hx : near B P i X E) (hy : near B P j Y E)
    (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖(actual P i t).1 - (actual P j t).1‖ ≤ difference X Y t + 2*E ∧
    ‖(X t).2 - (Y t).2‖ ≤ ‖(actual P i t).2 - (actual P j t).2‖ + 2*E := by
  have h₁ : ‖(X t).1-(actual P i t).1‖ ≤ E := (norm_fst_le _).trans (hx t ht)
  have h₂ : ‖(Y t).1-(actual P j t).1‖ ≤ E := (norm_fst_le _).trans (hy t ht)
  have v₁ : ‖(X t).2-(actual P i t).2‖ ≤ E := (norm_snd_le _).trans (hx t ht)
  have v₂ : ‖(Y t).2-(actual P j t).2‖ ≤ E := (norm_snd_le _).trans (hy t ht)
  constructor
  · rw [norm_sub_rev] at h₁
    unfold difference
    linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub (actual P i t).1 (X t).1 (actual P j t).1,
      norm_sub_le_norm_sub_add_norm_sub (X t).1 (Y t).1 (actual P j t).1]
  rw [norm_sub_rev] at v₂
  linarith only [v₁,v₂,norm_sub_le_norm_sub_add_norm_sub (X t).2 (actual P i t).2 (Y t).2,
    norm_sub_le_norm_sub_add_norm_sub (actual P i t).2 (actual P j t).2 (Y t).2]

def factor (C : ℝ) := 12 * (20+4*C)

/-- A true history controls the comparison kernel on every completing
prefix. The estimate is uniform over *all* enlarged radii, including
radii above one. -/
lemma witness (h : Shell P C) (hc : 0 < C) (pn : i ≠ j)
    (pq : 0 < q) (lo : ∀ t ∈ Icc 0 P.t₁, q ≤ P.qScale i j t)
    (eq : equivalent P i j) (st : 0 ≤ P.t₁)
    (cx : ContinuousOn X (Kick.span B)) (cy : ContinuousOn Y (Kick.span B))
    (hx : near B P i X E) (hy : near B P j Y E)
    (s₀ : s ≤ P.t₁) (hb : 0 < b) (hd : 0 < δ) (d : E ≤ δ) :
    peak (untilTime B s) b δ X Y ≤ ENNReal.ofReal (factor C / (b*q)) := by
  have eq₀ : factor C/(b*q) = 4*((20+4*C)*3/q)/b := by unfold factor; ring
  rw [eq₀]
  refine kernel hb (by positivity) hd (isClosed_Icc.inter isClosed_Iic)
    (cx.mono inter_subset_left) (cy.mono inter_subset_left) ?_
  intro p pd
  refine (measure_mono ?_).trans ((residence B h hc pn pq lo eq st (3*p)
    (by have := hd.trans_le pd; positivity)).trans_eq (by congr 1;ring))
  rintro t ⟨⟨ht,hs⟩,m⟩
  have a : t ∈ Icc (-B.Tbar) P.t₁ := ⟨ht.1,(mem_Iic.mp hs).trans s₀⟩
  exact ⟨a,(hx.pair hy a).1.trans (by linarith)⟩

end Residence

end
end CoulombR3.Section3.TwoChords

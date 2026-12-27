import NewtonI.Occupy.Past

open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords.Residence
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Weights
open NewtonI.Coarse (phaseAt)
open NewtonI.Spread (Short shortTime)
open CoulombR3.Section3.TwoChords.Residence (geometric negative_time)

set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 4500

variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
    {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z : Fin A.n}
    {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {s t t' p q Q H W a b d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3} {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}

def near (B : Coarse.Kit) (P : Trial A) (i : Fin A.n) (X : ℝ → PhasePoint)
    (E : ℝ) := ∀ t ∈ Icc (-B.Tbar) P.P.s, ‖X t - phaseAt P i t‖ ≤ E

lemma near.weaken (h : near B P i X E) (m : E ≤ W) : near B P i X W :=
  fun t a => (h t a).trans m

lemma near.pair (hx : near B P i X E) (hy : near B P j Y E)
    (ht : t ∈ Icc (-B.Tbar) P.P.s) :
    ‖(phaseAt P i t).1 - (phaseAt P j t).1‖ ≤ difference X Y t + 2*E ∧
    ‖(X t).2 - (Y t).2‖ ≤ ‖(phaseAt P i t).2 - (phaseAt P j t).2‖ + 2*E := by
  have h₁ : ‖(X t).1-(phaseAt P i t).1‖ ≤ E := (norm_fst_le _).trans (hx t ht)
  have h₂ : ‖(Y t).1-(phaseAt P j t).1‖ ≤ E := (norm_fst_le _).trans (hy t ht)
  have v₁ : ‖(X t).2-(phaseAt P i t).2‖ ≤ E := (norm_snd_le _).trans (hx t ht)
  have v₂ : ‖(Y t).2-(phaseAt P j t).2‖ ≤ E := (norm_snd_le _).trans (hy t ht)
  constructor
  · rw [norm_sub_rev] at h₁
    unfold difference
    linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub (phaseAt P i t).1 (X t).1 (phaseAt P j t).1,
      norm_sub_le_norm_sub_add_norm_sub (X t).1 (Y t).1 (phaseAt P j t).1]
  rw [norm_sub_rev] at v₂
  linarith only [v₁,v₂,norm_sub_le_norm_sub_add_norm_sub (X t).2 (phaseAt P i t).2 (Y t).2,
    norm_sub_le_norm_sub_add_norm_sub (phaseAt P i t).2 (phaseAt P j t).2 (Y t).2]

def factor (C : ℝ) := 12 * (20+2*C)

/-- A true history controls the comparison kernel on every completing
prefix. The estimate is uniform over *all* enlarged radii, including
radii above one. -/
lemma witness [Short B] (st : P.Stopped) (lt : P.light) (nb : ¬ P.P.tiny e)
    (pq : 0 < q) (lo : ∀ t ∈ P.P.J, q ≤ P.P.qAt e.l e.r t)
    (eq : equivalent P e.l e.r)
    (cx : ContinuousOn X (B.interval)) (cy : ContinuousOn Y (B.interval))
    (hx : near B P e.l X E) (hy : near B P e.r Y E)
    (s₀ : s ≤ P.P.s) (hb : 0 < b) (hd : 0 < δ) (d : E ≤ δ) :
    peak (untilTime B s) b δ X Y ≤ ENNReal.ofReal (factor P.Cdist / (b*q)) := by
  have eq₀ : factor P.Cdist/(b*q) = 4*((20+2*P.Cdist)*3/q)/b := by unfold factor; ring
  have hc := P.dist_pos
  rw [eq₀]
  refine kernel hb (by positivity) hd (isClosed_Icc.inter isClosed_Iic)
    (cx.mono inter_subset_left) (cy.mono inter_subset_left) ?_
  intro p pd
  refine (measure_mono ?_).trans ((residence B st lt nb pq lo eq (3*p)
    (by have := hd.trans_le pd; positivity)).trans_eq (by congr 1;ring))
  rintro t ⟨⟨ht,hs⟩,m⟩
  have a : t ∈ Icc (-B.Tbar) P.P.s := ⟨ht.1,(mem_Iic.mp hs).trans s₀⟩
  exact ⟨a,(hx.pair hy a).1.trans (by linarith)⟩

end
end NewtonI.TwoChords.Residence


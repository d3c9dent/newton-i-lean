import CoulombR3.Section3.CoordinatesGrid
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync Exterior Reduction.Blocks PinMoment Layout
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {τ : Pins.Times n}
  {M : SimpleGraph H.verts} {L : Layout H.verts} {d : H.verts → ℕ}
  {C B ε ν : ℝ} {i j l p : H.verts} {t u : ℝ} {x : R3}

namespace Grid
variable (g : Grid T H L M d τ C B ε ν)
include g

variable {k : ℕ} {R : ℝ} {y : PhasePoint}


theorem singleton (hu : u ∈ common P Q) (i : H.verts) (hx : ‖x‖ ≤ 1) (hr : 1 ≤ R)
    (hp : ∀ l, Layout.paired M l → (past M d l).card ≤ k →
       ∀ s ∈ common P Q, ‖rz T L M u i x s l‖ ≤ R)
    (a : ∀ q, ¬ M.Adj j q) (l : (past M d j).card ≤ k)
    (ht : t ∈ common P Q) (r : Relay H τ (depth d) T.field (duration P Q) j t (rz T L M u i x t j) y) :
    ‖y‖ ≤ (n:ℝ)^(6*ε)*R := by
  have nn : 0 ≤ (n:ℝ)^(6*ε) := by positivity
  induction h : d j using Nat.strong_induction_on generalizing j t with
  | ind w ih =>
    by_cases same : j = i
    · subst j
      apply (r.bound hu ht (g.origin hu ht i x a) g.tracks g.bound g.prop T.raw).trans
      apply mul_le_mul_of_nonneg_left _ nn
      rw [norm_smul,Real.norm_eq_abs,Prod.norm_def,norm_zero]
      exact (mul_le_of_le_one_left (by positivity) (jump_unit ..)).trans ((max_le zero_le_one hx).trans hr)
    cases e : L.parent j with
    | none =>
      have m : Moves H T.field j ⟨t,t,ht,ht⟩ 0 (rz T L M u i x t j) :=
        fun R _ => (map_zero R).trans (g.no_entry hu ht i x a same e).symm
      apply (r.bound ht ht m g.tracks g.bound g.prop T.raw).trans
      rw [norm_zero]
      exact mul_le_mul_of_nonneg_left (zero_le_one.trans hr) nn
    | some p =>
      have m := g.child hu ht i x a same e
      have lt := g.rooted.ord _ _ e
      have pk := (Finset.card_le_card (past_mono M lt.le)).trans l
      by_cases b : Layout.paired M p
      · exact (r.bound (g.shape j) ht m g.tracks g.bound g.prop T.raw).trans
          (mul_le_mul_of_nonneg_left (hp p b pk _ (g.shape j)) nn)
      have f := r.prepend (g.shape j) ht m (g.move e) (by simpa using lt) (g.stamp e (a p))
      exact ih (d p) (lt.trans_eq h) (fun q h => b ⟨q,h⟩) pk (g.shape j) f rfl

lemma all_blocks (hu : u ∈ common P Q) (i : H.verts) (hx : ‖x‖ ≤ 1) (hr : 1 ≤ R)
    (hs : 1 ≤ (n:ℝ)^(6*ε))
    (hp : ∀ l, Layout.paired M l → (past M d l).card ≤ k →
       ∀ s ∈ common P Q, ‖rz T L M u i x s l‖ ≤ R)
    (j : H.verts) (l : (past M d j).card ≤ k) (ht : t ∈ common P Q) :
    ‖rz T L M u i x t j‖ ≤ (n:ℝ)^(6*ε)*R := by
  by_cases b : Layout.paired M j
  · exact (hp _ b l _ ht).trans (le_mul_of_one_le_left (zero_le_one.trans hr) hs)
  exact g.singleton hu i hx hr hp (fun q h => b ⟨q,h⟩) l ht (Relay.id j.property ht _ _ _ _)
end Grid

end
end CoulombR3.Section3.Coordinates

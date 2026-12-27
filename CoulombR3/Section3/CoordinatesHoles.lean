import CoulombR3.Section3.CoordinatesMatching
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


open Sync Reduction.Blocks PinMoment
variable {P Q : GroupSystem n} {V : Set (Fin n)}
variable {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration} {p₁ p : LocalTestParams}
  {A M v w b Y X : ℝ} {H : Full n} {k : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {D : Path (duration P Q) (Op (State n))} {e : Sym2 H.verts}

variable {F : Finset (Sym2 (Fin n))} {Z ζ α ε c d ρ r : ℝ} {g R K : ℕ}
  {J S₀ U₀ : Finset (Sym2 H.verts)}

def holes (H : Full n) := edges (⊤ : SimpleGraph H.verts) \ edges H.coe

lemma holes_iff {i j : H.verts} :
    s(i,j) ∈ holes H ↔ i.val ≠ j.val ∧ s(i.val,j.val) ∉ H.edgeSet := by
  rw [holes,Finset.mem_sdiff,edges_iff,edges_iff]
  exact and_congr (by simp [Subtype.ext_iff]) Iff.rfl

lemma hole_facts (h : e ∈ holes H) :
    touching29 H (embedEdge H e) ∧ (∀ x ∈ embedEdge H e, x ∈ H.verts) := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨ne,no⟩ := holes_iff.mp h
    exact ⟨⟨no,i,j,rfl,i.property,ne⟩,by simp [embedEdge]⟩

lemma holes_sum {N : ℝ} (hn : 1 < N) (hz : 2*ε < ζ) (ha : 0 < α)
    (F : Finset (Sym2 (Fin n))) (H : Full n) (f : Sym2 (Fin n) → ℝ) (hp : ∀ e, 0 < f e)
    (small : ∀ e, touching29 H e → (∀ x ∈ e, x ∈ H.verts) → min (f e) (N^ζ) ≤ N^(2*ε-α))
    (bound : ∀ j ≤ 2, (∑ e ∈ boundary29 F H j, clipped29 (N^ζ) f H e) ≤ N^(2*ε-α*j)) :
    ∑ e ∈ holes H, f (embedEdge H e) ≤ 2*N^(2*ε-α) := by
  let u := clipped29 (N^ζ) f H
  let D := fun j => boundary29 F H j
  have nn (e) : 0 ≤ u e := by
    unfold u clipped29
    split; exact le_min (hp e).le (Real.rpow_nonneg (by linarith) _)
    exact (hp e).le
  have eq (e) (he : e ∈ holes H) : f (embedEdge H e) = u (embedEdge H e) := by
    obtain ⟨q,l⟩ := hole_facts he
    unfold u clipped29
    rw [ite_eq_left l]
    have h := (small _ q l).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn (by linarith : 2*ε-α < ζ))
    exact (min_eq_left ((min_lt_iff.mp h).resolve_right (lt_irrefl _)).le).symm
  have sub : (holes H).image (embedEdge H) ⊆ D 1 ∪ D 2 := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨q,l⟩ := hole_facts he
    by_cases f : embedEdge H e ∈ F
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,q,by rw [jump29,ite_eq_left l]; simp [f]⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,q,by rw [jump29,ite_eq_left l]; simp [f]⟩)
  rw [Finset.sum_congr rfl eq,← Finset.sum_image (embed_inj H).injOn]
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i)).trans
  have dd : Disjoint (D 1) (D 2) := by
    refine Finset.disjoint_left.mpr ?_
    intro i h j
    exact (show (1:ℕ) ≠ 2 by decide) ((Finset.mem_filter.mp h).2.2.symm.trans
      (Finset.mem_filter.mp j).2.2)
  rw [Finset.sum_union dd]
  rw [two_mul]
  refine add_le_add (by simpa using bound 1 (by norm_num)) ((bound 2 le_rfl).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le hn.le
  norm_num; linarith

end
end CoulombR3.Section3.Coordinates

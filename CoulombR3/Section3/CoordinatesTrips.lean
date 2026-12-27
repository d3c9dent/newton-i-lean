import CoulombR3.Section3.CoordinatesJoint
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


open SimpleGraph Sync
variable {H : Full n} {τ : Pins.Times n} {D : Fin n → ℕ}
  {i j p : Fin n} {I : Fin n → Trip a} {W : (⊤ : SimpleGraph (Fin n)).Walk i j}


structure Train (H : Full n) (τ : Pins.Times n) (D : Fin n → ℕ)
    {i j : Fin n} (W : (⊤ : SimpleGraph (Fin n)).Walk i j) (I : Fin n → Trip a) : Prop where
  simple : W.IsPath
  inside : W.toSubgraph ≤ H
  lower : ∀ x ∈ W.support, D i ≤ D x
  links : ∀ l < W.length, let x := W.getVert l; let y := W.getVert (l+1)
    H.Adj x y ∧ (I x).dst = PinMoment.pin (τ s(x,y)) ∧ (I y).src = PinMoment.pin (τ s(x,y))

namespace Train
lemma single {i : Fin n} (m : i ∈ H.verts) (τ : Pins.Times n) (D : Fin n → ℕ) (I : Fin n → Trip a) :
    Train H τ D (.nil (u:=i)) I := by
  refine ⟨by simp,?_,by simp,by simp⟩
  rwa [Walk.toSubgraph,singletonSubgraph_le_iff]

lemma replace (r : Train H τ D W I) {s} (hs : s ∈ Icc 0 a) :
    Train H τ D W (update I i ⟨s,(I i).dst,hs,(I i).right⟩) := by
  refine ⟨r.simple,r.inside,r.lower,?_⟩
  intro l hl
  have ne : W.getVert (l+1) ≠ i := by
    intro e
    have : l+1 = 0 := r.simple.getVert_injOn (show l+1 ≤ W.length from hl)
      (show 0 ≤ W.length from Nat.zero_le _) (by simpa using e)
    omega
  have eq (x) : (update I i ⟨s,(I i).dst,hs,(I i).right⟩ x).dst = (I x).dst := by
    by_cases h : x = i <;> simp [h]
  exact ⟨(r.links l hl).1,(eq _).trans (r.links l hl).2.1,by
    rw [update_of_ne ne]; exact (r.links l hl).2.2⟩

lemma prepend (r : Train H τ D W I) (e : H.Adj p i) (h : D p < D i)
    (time : (I i).src = PinMoment.pin (τ s(p,i))) :
    Train H τ D (W.cons (H.adj_sub e)) (update I p (⟨(I i).src,(I i).src,(I i).left,(I i).left⟩)) := by
  have free {x} (m : x ∈ W.support) : x ≠ p := by
    rintro rfl; exact h.not_ge (r.lower _ m)
  refine ⟨?_,?_,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_cons,List.nodup_cons]
    exact ⟨fun m => free m rfl,(Walk.isPath_def _).mp r.simple⟩
  · rw [Walk.toSubgraph]
    exact sup_le ((subgraphOfAdj_le_iff ..).mpr e) r.inside
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact le_rfl
    exact (h.trans_le (r.lower _ m)).le
  intro l hl
  cases l with
  | zero =>
    simp only [Walk.getVert_zero,Walk.getVert_cons_succ,update_self,
      update_of_ne (ne_of_apply_ne D h.ne')]
    exact ⟨e,time,time⟩
  | succ l =>
    rw [Walk.length_cons] at hl
    simp only [Walk.getVert_cons_succ,update_of_ne (free (W.getVert_mem_support _))]
    exact r.links l (Nat.lt_of_succ_lt_succ hl)
end Train

end
end CoulombR3.Section3.Coordinates

import CoulombR3.Section3.CoordinatesRun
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


open SimpleGraph Reduction.Blocks Layout
namespace Replay
variable {V : Set (Fin n)} {M : SimpleGraph V} {L : Layout V}
  {W : Type} [Fintype W] {D R : SimpleGraph W} {f : W → V} {d : V → ℕ}
  {o : Option R.ConnectedComponent} {S J B : Finset (Live D R)} {e g : Live D R}
  {v w : R.ConnectedComponent} {x y : W}
attribute [local instance high] liveEq

variable {q : Rates V} {Z : Finset (Sym2 V)} {i j k : ℕ} {l m : List (Move V)}
    {μ : Sym2 W → ℝ} {P : Record D R}

variable {r : R.ConnectedComponent → W} {C : List (Live D R)} {K T : Finset (Live D R)}
    {A : List (Sym2 W)} {pay : ℕ → Finset (Live D R) → Finset (Live D R) → Prop}

omit [Fintype W] in
lemma split_lift {A B : List (Sym2 W)} (u : Injective f) (nd : (A++B).Nodup)
    (h : Disjoint (lift f (A++B)) Z) :
    Disjoint (lift f A) (lift f B ∪ Z) ∧ Disjoint (lift f B) Z := by
  rw [lift_append,Finset.disjoint_union_left] at h
  refine ⟨Finset.disjoint_union_right.mpr ⟨?_,h.1⟩,h.2⟩
  have b := nd.map (Sym2.map.injective u)
  rw [List.map_append,List.nodup_append] at b
  exact Finset.disjoint_left.mpr fun _ m n => b.2.2 _ (List.mem_toFinset.mp m) _ (List.mem_toFinset.mp n) rfl

omit [Fintype W] in
lemma lift_list (T : Finset (Live D R)) (f : W → V) :
    lift f (T.toList.map Subtype.val) = T.image (across f) := by
  ext a
  simp [lift,across]

def Pays (o : Option R.ConnectedComponent) (f : W → V) (q : Rates V)
    (μ : Sym2 W → ℝ) (pay : ℕ → Finset (Live D R) → Finset (Live D R) → Prop) (j : ℕ) :=
  ∀ i, i < j → ∀ B T, (∃ e ∈ B, ∀ f ∈ B, EdgeChain left right B e f) →
    Core left right o B → Ready left right o B i (fun e => μ e.val) q.lo q.hi →
    T ⊆ B → (liftGraph T).IsAcyclic → Chords B T μ → pay i B T →
    ∀ e ∈ B \ T, q.chord i (across f e)

lemma trace_le (z : BoundTrace D R o μ q.lo q.hi r pay i S A j P K) : i ≤ j := by
  induction z with
  | stop => omega
  | batch _ _ _ _ _ _ _ _ _ _ ih => omega

lemma group_support (sub : B ⊆ S) (f : W → V) :
    Supported f o S (B.image (across f)) := by
  intro e h
  obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp h
  exact Supported.one o (sub m) _ (Finset.mem_singleton_self _)

omit [Fintype W] in
lemma group_check (h : ∀ e ∈ B \ T, q.chord i (across f e)) :
    Check L M q i Z (.group ((B \ T).image (across f))) := by
  intro e m
  obtain ⟨u,z,rfl⟩ := Finset.mem_image.mp m
  exact h u z

end Replay

end
end CoulombR3.Section3.Coordinates

import CoulombR3.Section3.CoordinatesForced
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

def lift (f : W → V) (A : List (Sym2 W)) := (A.map (Sym2.map f)).toFinset

omit [Fintype W] in
@[simp] lemma lift_cons {b : Sym2 W} : lift f (b::A) = insert (Sym2.map f b) (lift f A) := by
  simp [lift]

omit [Fintype W] in
@[simp] lemma lift_append {b : List (Sym2 W)} : lift f (A++b) = lift f A ∪ lift f b := by
  simp [lift]

omit [Fintype W] in
lemma ReadLog.split {Q : Record D R} (z : ReadLog L f (P++Q)) :
    ReadLog L f P ∧ ReadLog L f Q :=
  ⟨fun _ _ h => z _ _ (List.mem_append_left _ h),fun _ _ h => z _ _ (List.mem_append_right _ h)⟩

def Skipped (L : Layout V) (f : W → V) (A : List (Sym2 W)) :=
  ∀ x y, s(x,y) ∈ A → L.parent (f y) ≠ some (f x)

omit [Fintype W] in
lemma Skipped.gone (g : Skipped L f A) (m : e.val ∈ A) : Gone L f e :=
  fun _ _ h => g _ _ (h.symm ▸ m)

omit [Fintype W] in
lemma Skipped.sub (g : Skipped L f A) {B : List (Sym2 W)} (s : ∀ e ∈ B, e ∈ A) :
    Skipped L f B := fun x y h => g x y (s _ h)

lemma advance_run (h : L.Earlier d)
    (run : RootRun D R o μ q.lo q.hi r i S C P K)
    (a : Flow L f o S) (z : ReadLog L f P) (g : Skipped L f (C.map Subtype.val)) :
    Flow L f o K := by
  induction run with
  | done => exact a
  | next _ _ p _ _ ih =>
    exact ih ((a.skip (g.gone (List.mem_cons_self ..))).prune p (z.split.1.log h))
      z.split.2 (g.sub (fun _ m => List.mem_cons_of_mem _ m))

theorem run_book (c : Chart M f R o) (h : L.Rooted M d)
    (w : ∀ e : Live D R, μ e.val = q.mass (across f e))
    (run : RootRun D R o μ q.lo q.hi r i S C P K)
    (a : Flow L f o S) (z : ReadLog L f P) (g : Skipped L f (C.map Subtype.val))
    (nd : (C.map Subtype.val).Nodup) (dis : Disjoint (lift f (C.map Subtype.val)) Z)
    (sup : Supported f o K Z) :
    ∃ l, Book L M q Z i l (i+C.length) ∧ covered l = lift f (C.map Subtype.val) ∧
      Supported f o S (covered l ∪ Z) := by
  induction run with
  | done => exact ⟨[],.nil _,rfl,by simpa using sup⟩
  | @next S i e J K P C Q core rule p _ run ih =>
    have go := g.gone (e:=e) (List.mem_cons_self ..)
    have y := (a.skip go).prune p (z.split.1.log h.ord)
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.map_cons,lift_cons,Finset.disjoint_insert_left] at dis
    obtain ⟨b,bk,eq,zone⟩ := ih y z.split.2
      (g.sub fun _ m => List.mem_cons_of_mem _ m) nd.2 dis.2 sup
    obtain ⟨m,t,u⟩ := forced c h a (w e) z.split.1 go rule p zone
    have l : Disjoint m.edges (covered b ∪ Z) := by
      rw [t,eq,Finset.disjoint_singleton_left]
      intro j
      rcases Finset.mem_union.mp j with j|j
      · apply nd.1
        exact (List.mem_map_of_injective (Sym2.map.injective c.inj)).mp (List.mem_toFinset.mp j)
      exact dis.1 j
    have mS : e ∈ S := rule.elim And.left (fun q => q.2.1.1)
    refine ⟨m::b,?_,?_,?_⟩
    · rw [List.length_cons,show i + (C.length+1) = i+1+C.length by omega]
      exact .cons u l bk
    · rw [covered_cons,t,eq,List.map_cons,lift_cons,Finset.singleton_union]
      rfl
    rw [covered_cons,t,Finset.union_assoc]
    exact (Supported.one o mS).union (zone.mono ((prune_order p).1.trans (Finset.erase_subset ..)))

end Replay

end
end CoulombR3.Section3.Coordinates

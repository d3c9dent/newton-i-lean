import CoulombR3.Section3.CoordinatesLive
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

abbrev Record (D R : SimpleGraph W) := List (R.ConnectedComponent × Live D R)

def Log (L : Layout V) (f : W → V) (P : Record D R) :=
  ∀ v e, (v,e) ∈ P → Enter L f v e

lemma Flow.prune (a : Flow L f o S) {P : Record D R} (p : Pruned left right o S J P)
    (z : Log L f P) : Flow L f o J := by
  induction p with
  | stop => exact a
  | step l _ ih =>
    exact ih (a.pop l (z _ _ (List.mem_cons_self ..)))
      (fun _ _ h => z _ _ (List.mem_cons_of_mem _ h))

lemma Flow.cut (a : Flow L f o S) (h : ClosedPart left right S B) :
    Flow L f o (S \ B) := by
  intro x p b l
  obtain ⟨y,rfl,r|⟨n,e,m,q⟩⟩ := a x p (b.mono Finset.sdiff_subset) l
  · exact ⟨y,rfl,.inl r⟩
  obtain ⟨g,t,u⟩ := b.resolve_left n
  exact ⟨y,rfl,.inr ⟨n,e,Finset.mem_sdiff.mpr ⟨m,fun he =>
    (Finset.mem_sdiff.mp t).2 (h.2 e he _ (contact (Sym2.eq_swap.trans q)) g
      (Finset.mem_sdiff.mp t).1 u)⟩,q⟩⟩

omit [Fintype W] in
lemma Enter.of_parent (ord : L.Earlier d)
    (eq : s(x,y) = e.val) (cc : R.connectedComponentMk y = v)
    (p : L.parent (f y) = some (f x)) : Enter L f v e := by
  intro a b h z
  rcases Sym2.eq_iff.mp (h.trans eq.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cc
  exact ((ord _ _ p).not_ge (ord _ _ z).le).elim

lemma Flow.stops (c : Chart M f R o) (a : Flow L f o S)
    (l : Leaf left right o S (R.connectedComponentMk x) e)
    (v : Enter L f (R.connectedComponentMk x) e)
    (r : Leaf left right o S (R.connectedComponentMk y) g) (ne : g ≠ e) :
    Stops L M (f x) (f y) := by
  refine .inl ⟨zone f o (S.erase e),(a.pop l v).closed c,?_,?_⟩
  · exact fun t => no_leaf l ((zone_iff c.inj).mp t)
  exact (zone_iff c.inj).mpr (.inr ⟨g,Finset.mem_erase.mpr ⟨ne,r.2.1⟩,r.2.2.1⟩)

lemma after_leaf {P : Record D R} (p : Pruned left right o S J P)
    (l : Leaf left right o S v e) (rem : e ∉ J) : ¬Awake o J v :=
  fun h => no_leaf l (h.mono (fun _ hb => Finset.mem_erase.mpr
    ⟨fun q => rem (q ▸ hb),(prune_order p).1 hb⟩))

lemma gone_leaf {P : Record D R} (p : Pruned left right o S J P)
    (l : Leaf left right o S v e) (h : (v,e) ∈ P) : ¬Awake o J v := by
  apply after_leaf p l
  clear l
  induction p with
  | stop => simp at h
  | step a p ih =>
    rcases List.mem_cons.mp h with eq|m
    · have j := (Prod.mk.inj eq).2
      intro k
      exact (Finset.mem_erase.mp ((prune_order p).1 k)).1 j
    exact ih m

end Replay

end
end CoulombR3.Section3.Coordinates

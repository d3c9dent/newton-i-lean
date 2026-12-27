import CoulombR3.Section3.CoordinatesGuard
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
local instance (priority := high) liveEq (D R : SimpleGraph W) : DecidableEq (Live D R) :=
  fun x y => Classical.propDecidable (x = y)

structure Chart (M : SimpleGraph V) (f : W → V) (R : SimpleGraph W)
    (o : Option R.ConnectedComponent) : Prop where
  inj : Injective f
  inside : ∀ ⦃x y⦄, R.Reachable x y → o ≠ some (R.connectedComponentMk x) → M.Reachable (f x) (f y)
  lift : ∀ ⦃x j⦄, M.Reachable (f x) j → ∃ y, f y = j ∧ R.Reachable x y

def Awake (o : Option R.ConnectedComponent) (S : Finset (Live D R)) (v : R.ConnectedComponent) :=
  o = some v ∨ ∃ e ∈ S, touches left right e v

def zone (f : W → V) (o : Option R.ConnectedComponent) (S : Finset (Live D R)) : Set V :=
  {j | ∃ x, f x = j ∧ Awake o S (R.connectedComponentMk x)}

def Flow (L : Layout V) (f : W → V) (o : Option R.ConnectedComponent) (S : Finset (Live D R)) :=
  ∀ x p, Awake o S (R.connectedComponentMk x) → L.parent (f x) = some p →
    ∃ y, f y = p ∧ (R.Reachable x y ∨
      (o ≠ some (R.connectedComponentMk x) ∧ ∃ e ∈ S, s(y,x) = e.val))

def Enter (L : Layout V) (f : W → V) (v : R.ConnectedComponent) (e : Live D R) :=
  ∀ x y, s(x,y) = e.val → L.parent (f y) = some (f x) → R.connectedComponentMk y = v

def Gone (L : Layout V) (f : W → V) (e : Live D R) :=
  ∀ x y, s(x,y) = e.val → L.parent (f y) ≠ some (f x)

lemma contact (h : s(x,y) = e.val) : touches left right e (R.connectedComponentMk x) := by
  unfold touches left right
  rcases Sym2.eq_iff.mp ((ends_eq e.val).trans h.symm) with ⟨a,b⟩|⟨a,b⟩
  · exact .inl (congrArg _ a)
  exact .inr (congrArg _ b)

lemma Awake.mono (a : Awake o J v) (s : J ⊆ S) : Awake o S v := by
  rcases a with h|⟨e,b,c⟩
  · exact .inl h
  exact .inr ⟨e,s b,c⟩

lemma no_leaf (l : Leaf left right o S v e) : ¬ Awake o (S.erase e) v := by
  rintro (h|⟨a,b,c⟩)
  · exact l.1 h
  exact (leaf_free l).2 a b c

lemma Flow.closed (a : Flow L f o S) (c : Chart M f R o) : Closed L M (zone f o S) := by
  constructor
  · rintro _ j h ⟨x,rfl,b⟩
    obtain ⟨y,p,r⟩ := c.lift h
    exact ⟨y,p,ConnectedComponent.sound r ▸ b⟩
  rintro _ j h ⟨x,rfl,b⟩
  obtain ⟨y,p,r|⟨_,e,m,q⟩⟩ := a x j b h
  · exact ⟨y,p,ConnectedComponent.sound r ▸ b⟩
  exact ⟨y,p,.inr ⟨e,m,contact q⟩⟩

lemma zone_iff (c : Injective f) : f x ∈ zone f o S ↔ Awake o S (R.connectedComponentMk x) := by
  constructor
  · rintro ⟨y,h,h'⟩; rwa [← c h]
  exact fun b => ⟨x,rfl,b⟩

lemma Flow.erased (a : Flow L f o S) (e : Live D R)
    (z : ∀ x y, s(y,x) = e.val → L.parent (f x) = some (f y) →
      ¬ Awake o (S.erase e) (R.connectedComponentMk x)) :
    Flow L f o (S.erase e) := by
  intro x p b h
  obtain ⟨y,rfl,r|⟨n,g,m,q⟩⟩ := a x p (b.mono (Finset.erase_subset ..)) h
  · exact ⟨y,rfl,.inl r⟩
  exact ⟨y,rfl,.inr ⟨n,g,Finset.mem_erase.mpr ⟨fun eq => z x y (eq ▸ q) h b,m⟩,q⟩⟩

lemma Flow.skip (a : Flow L f o S) (g : Gone L f e) : Flow L f o (S.erase e) :=
  a.erased e (fun _ _ q h => (g _ _ q h).elim)

lemma Flow.pop (a : Flow L f o S) (l : Leaf left right o S v e) (z : Enter L f v e) :
    Flow L f o (S.erase e) := by
  apply a.erased
  intro x y h p
  rw [z y x h p]
  exact no_leaf l

end Replay

end
end CoulombR3.Section3.Coordinates

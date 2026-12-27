import CoulombR3.Section3.CoordinatesLevels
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

def depth {V : Set (Fin n)} (d : V → ℕ) (i : Fin n) := if h : i ∈ V then d ⟨i,h⟩ else 0

@[simp] lemma depth_eq {V : Set (Fin n)} (d : V → ℕ) (i : V) : depth d i = d i :=
  dite_eq_left i.property

structure Grid (T : Twin P Q) (H : Full n) (L : Layout H.verts)
    (M : SimpleGraph H.verts) (d : H.verts → ℕ) (τ : Pins.Times n) (C B ε ν : ℝ) : Prop where
  rooted : L.Rooted M d
  fit : L.Fits (duration P Q)
  bound : duration P Q ≤ B
  tracks : Pins.Tracks H B τ C
  move : ∀ ⦃i j⦄, L.parent i = some j → H.Adj j i
  stamp : ∀ ⦃i j⦄, L.parent i = some j → ¬ M.Adj i j → L.anchor i = PinMoment.pin (τ s(j.val,i.val))
  pairs : ∀ ⦃i j⦄, M.Adj i j → Diagonal.eligible (labels T.size T.l.one)
    (labels T.size T.r.one) ν s(i.val,j.val)
  prop : Propagation H (duration P Q) ((C+2)*B) n ε ν T.kE
    (Diagonal.eligible (labels T.size T.l.one) (labels T.size T.r.one) ν)

def rz (T : Twin P Q) (L : Layout H.verts) (M : SimpleGraph H.verts)
    (u : ℝ) (i : H.verts) (x : R3) := L.column T.ha (T.ref M) u i x

namespace Grid
variable (g : Grid T H L M d τ C B ε ν)
include g

lemma shape (j : H.verts) : L.anchor j ∈ common P Q := ⟨le_max_right ..,g.fit j⟩

lemma origin (hu : u ∈ common P Q) (ht : t ∈ common P Q) (i : H.verts) (x : R3)
    (a : ∀ q, ¬ M.Adj i q) :
    Moves H T.field i ⟨u,t,hu,ht⟩ (jumpSign (L.anchor i) t u • ((0:R3),x))
      (rz T L M u i x t i) := by
  intro R r
  have b := g.rooted.cross g.fit (T.ref_reg g.rooted g.fit) (T.isolated M) hu i x
    (show M.Reachable i i from .rfl) ht
  unfold rz
  rw [b,map_smul,T.single_step M i a r,fire_apply,ite_eq_left rfl]

lemma child (hu : u ∈ common P Q) (ht : t ∈ common P Q) (i : H.verts) (x : R3)
    (a : ∀ q, ¬ M.Adj j q) (ne : j ≠ i) (e : L.parent j = some p) :
    Moves H T.field j ⟨L.anchor j,t,g.shape j,ht⟩ (rz T L M u i x (L.anchor j) p)
      (rz T L M u i x t j) := by
  intro R r
  have b : ¬ M.Reachable j i := fun c => (pair_reach g.rooted.mt c).elim ne (a _)
  have eq := g.rooted.copy g.fit (T.ref_reg g.rooted g.fit) (M:=M) (j:=j) .rfl e u i x
  have z := Layout.without (L:=L) (ha:=T.ha) (T.isolated M) i j b u x (g.shape j) ht hu
  unfold rz
  rw [z,T.single_step M j a r,eq]

lemma no_entry (hu : u ∈ common P Q) (ht : t ∈ common P Q) (i : H.verts) (x : R3)
    (a : ∀ q, ¬ M.Adj j q) (ne : j ≠ i) (e : L.parent j = none) :
    rz T L M u i x t j = 0 := by
  have b : ¬ M.Reachable j i := fun c => (pair_reach g.rooted.mt c).elim ne (a _)
  have reg := T.ref_reg g.rooted g.fit
  have z := Layout.without (L:=L) (ha:=T.ha) (T.isolated M) i j b u x (g.shape j) ht hu
  unfold rz
  rw [z]
  apply (T.isolated M).zero_step _ T.ha ht (g.shape j) j .rfl
  intro l h
  rw [← g.rooted.together g.fit reg h]
  exact (L.root e _).symm.trans (L.measurements T.ha _ g.fit reg _ _ j)

end Grid

end
end CoulombR3.Section3.Coordinates

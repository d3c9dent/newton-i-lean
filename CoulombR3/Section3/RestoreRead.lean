import CoulombR3.Section3.RestoreCompare
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks
open Coordinates.Range
variable {c : Scene H} {η : ℝ} {e : w.Tiny ε} {x y z : H.verts} {j₁ : Sym2 H.verts}
  {s₀ u₀ : ℝ}

variable {b₁ b₂ : State n} {z₁ z₂ : Phases H.verts}

def castPin (t : ℝ) (z : PhasePoint) : PhasePoint := (z.1+min t 0 • z.2,z.2)
def segment (P : GroupSystem n) (i j : Fin n) (t : ℝ) :=
  castPin t (history P (pin t) i-history P (pin t) j)
def observed (P : GroupSystem n) (c : Scene H) (i : H.verts) :=
  castPin (c.L.clock i) (c.L.row i (history P (c.L.anchor i)))

lemma read_eq (a : history P 0 = fill b₁ z₁) (p : Physical P) (fit : c.L.Fits P.t₁) (i) :
    c.L.measure b₁ z₁ i = observed P c i := by
  rw [Layout.measure,slide_val]
  unfold Layout.unsheared
  rw [← a,← p.realized (show c.L.anchor i ∈ Icc 0 P.t₁ from ⟨le_max_right ..,fit i⟩)]
  rfl

lemma undo (t : ℝ) : Injective (castPin t) := by
  intro x y h
  have q := congrArg Prod.snd h
  change x.2 = y.2 at q
  refine Prod.ext ?_ q
  have a : x.1+min t 0 • x.2 = y.1+min t 0 • y.2 := congrArg Prod.fst h
  rw [q] at a
  exact add_right_cancel a

def ReadSame (c : Scene H) (x : H.verts) (P Q : GroupSystem n) :=
  ∀ i, i = x ∨ c.L.parent i ≠ none → observed P c i = observed Q c i

lemma read_root (q : ReadSame c x P Q) (m : c.L.parent x = none) :
    err P Q x (c.L.anchor x) = 0 := by
  have b := undo _ (q x (.inl rfl))
  rw [c.L.root m,c.L.root m] at b
  have l : dx P Q x (c.L.anchor x) = 0 := sub_eq_zero.mpr (congrArg Prod.fst b)
  have r : dv P Q x (c.L.anchor x) = 0 := sub_eq_zero.mpr (congrArg Prod.snd b)
  simp [err,l,r]

lemma read_link (q : ReadSame c x P Q) (m : c.L.parent y = some z) :
    dy P Q y z (c.L.anchor y) = 0 ∧ dw P Q y z (c.L.anchor y) = 0 := by
  have b := undo _ (q y (.inr (by simp [m])))
  rw [c.L.child m,c.L.child m] at b
  have e : history P (c.L.anchor y) y-history Q (c.L.anchor y) y =
      history P (c.L.anchor y) z-history Q (c.L.anchor y) z := by
    linear_combination (norm:=abel) b
  exact ⟨sub_eq_zero.mpr (congrArg Prod.fst e),sub_eq_zero.mpr (congrArg Prod.snd e)⟩

lemma pin_from_rows (q : ReadSame c x P Q) (l : c.Legal w) : Pinned P Q c := by
  intro i j a
  have t := l.tree
  rcases t.join a with h|h
  · have e : activeTime c i j = c.L.anchor i := by
      unfold activeTime
      split
      · rfl
      rename_i n
      rw [Layout.anchor,t.other h n,Sym2.eq_swap]; rfl
    rw [e]; exact read_link q h
  have e : activeTime c i j = c.L.anchor j := by
    unfold activeTime
    split
    · rename_i n; exact t.same n
    rename_i n
    rw [Layout.anchor,t.other h (fun g => n g.symm)]; rfl
  rw [e]
  obtain ⟨p,r⟩ := read_link q h
  exact ⟨sub_eq_zero.mpr (sub_eq_zero.mp p).symm,sub_eq_zero.mpr (sub_eq_zero.mp r).symm⟩

end
end CoulombR3.Section3.Restoration

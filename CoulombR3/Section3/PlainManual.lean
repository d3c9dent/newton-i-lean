import CoulombR3.Section3.PlainSpans
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Pins
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : X → ℝ} {f : X → ℝ → ℝ}

open Section2.Particles Diagonal Orbit TreeVolume Repeat
variable {P : X → GroupSystem n} {B : ExtendedBackground} {U : Calibration}
  {p : LocalTestParams} {A d : ℝ} {t : X → ℝ} {j : Sym2 (Fin n)}

variable {e : (x : X) → LocalEdge (P x)}

variable {r : Coordinates.Range} {bM : ℝ}

namespace Surveyed
variable (h : Surveyed B U r A d bM P)
include h

variable {H : Full n} {hn : 3 ≤ n} {c : ∀ x, (P x).cls = fun _ => 0}
    {s : X → Pins.Times n}

open Coordinates Coordinates.Range Coordinates.Replay Reduction.Blocks PinMoment
variable {i : ℕ} {F : SimpleGraph H.verts} {C : Finset (Sym2 H.verts)} {j' : Sym2 H.verts}

variable {T : SimpleGraph H.verts} {L : Layout H.verts}
    {Z : Finset (Sym2 H.verts)} {l : List (Move H.verts)} {y : Move H.verts}
    {b₁ b₂ : ℕ}

def funds (q : Rates V) (i : ℕ) : Move V → Prop
  | .weak e => q.mass e ≤ q.lo i
  | .ordinary e _ => q.mass e ≤ q.hi i
  | .group E => ∀ e ∈ E, q.chord i e

lemma fundsB (v : y.edges ⊆ Coordinates.edges H.coe) :
    Known fun x => funds (r.price B A k i H F hn (c x)) b₁ y := by
  have m (e) (u : e ∈ Coordinates.edges H.coe) :
      Measurable fun x => Pins.weight B A (edge H hn (c x) e) :=
    h.price (fixed_edge hn c (embedded u)) A
  cases y with
  | weak e => exact Known.le (m e (v (Finset.mem_singleton_self _))) (h.number.pow_const _)
  | ordinary e t => exact Known.le (m e (v (Finset.mem_singleton_self _))) (h.number.pow_const _)
  | group E => exact Known.each fun e _ => h.rateB _ _ _ _ e

lemma approveB (v : y.edges ⊆ Coordinates.edges H.coe) :
    Known fun x => Approve L T (r.price B A k i H F hn (c x)) b₁ Z y := by
  let q x := r.price B A k i H F hn (c x)
  apply Known.bits (fun x (_ : Unit) => funds (q x) b₁ y) (fun _ => h.fundsB v)
  intro x z t u
  refine ⟨?_,u.common⟩
  intro a L' b m
  have w : Check L' T (q x) b₁ Z y := u.apply L' b m
  have j := t ()
  change Check L' T (q z) b₁ Z y
  cases y with
  | weak => exact j.mp w
  | ordinary => exact ⟨j.mp w.1,w.2⟩
  | group => exact j.mp w

lemma manualB (v : covered l ⊆ Coordinates.edges H.coe) :
    Known fun x => Manual L T (r.price B A k i H F hn (c x)) Z b₁ l b₂ := by
  induction l generalizing b₁ with
  | nil =>
    exact (Known.const (b₁ = b₂)).congr fun x =>
      ⟨fun e => by cases e; exact .nil _,fun m => by cases m; rfl⟩
  | cons y l ih =>
    have left : y.edges ⊆ Coordinates.edges H.coe := Finset.subset_union_left.trans v
    have right : covered l ⊆ Coordinates.edges H.coe := Finset.subset_union_right.trans v
    have a := h.approveB (T:=T) (L:=L) (F:=F) (hn:=hn) (c:=c) (k:=k) (i:=i)
      (b₁:=b₁) (Z:=covered l ∪ Z) left
    exact (a.both ((Known.const (Disjoint y.edges (covered l ∪ Z))).both
      (ih (b₁:=b₁+1) right))).congr fun _ =>
      ⟨fun ⟨p,d,l⟩ => .cons p d l,fun m => by cases m with | cons a b c => exact ⟨a,b,c⟩⟩
end Surveyed

end
end CoulombR3.Section3.FirstEquality

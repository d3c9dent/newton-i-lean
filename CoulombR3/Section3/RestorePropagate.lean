import CoulombR3.Section3.RestoreRoute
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

def originCost (w : Coordinates.Range) (B : ExtendedBackground) (Z : ℝ) (k b : ℕ) :=
  Real.exp (rate B*(1 + w.variation Z k b * B.T + 2*w.g + 1))

def Bridges (P Q : GroupSystem n) (c : Scene H) (J : SimpleGraph H.verts) (C : ℝ) :=
  ∀ x y, J.Adj x y → ¬ c.forest.Adj x y →
    distE P Q x.val y.val (pin (c.t s(x.val,y.val))) ≤ C

lemma dist_nn (P Q : GroupSystem n) (x y : Fin n) (s : ℝ) : 0 ≤ distE P Q x y s := by
  unfold distE; positivity

namespace Duo
variable (h : Duo w B U M ε d Z D A k b c T)
include h

variable {M₀ : ℝ}
theorem reach (dp : 0 < D) (p : 0 ≤ M₀) (r : Residual B P Q H M₀)
    (cc : 0 ≤ C) {J : SimpleGraph H.verts} (sub : J ≤ H.coe)
    (con : J.Connected) (cross : Bridges P Q c J C) {s : ℝ}
    (hs : s ∈ common P Q) (zero : err P Q x s = 0)
    (y : H.verts) (hu : u₀ ∈ common P Q) :
    err P Q y u₀ ≤ originCost w B Z k b *
      (2*(width D n+1)*M₀+(2*w.g:ℕ)*C) := by
  obtain ⟨W,path⟩ := (con x y).exists_isPath
  let f : ℕ → H.verts := W.getVert
  let τ := fun i => activeTime c (f i) (f (i+1))
  let m := fun i => distE P Q (f i) (f (i+1)) (τ i)
  have s₁ : InjOn f (Iic W.length) := path.getVert_injOn
  have j (i) (hi : i < W.length) : J.Adj (f i) (f (i+1)) := W.adj_getVert_succ hi
  have a (i) (hi : i < W.length) : H.Adj (f i) (f (i+1)) := sub (j i hi)
  have n : W.length ≤ (edges H.coe).card := by
    rw [← Finset.card_range W.length]
    exact Finset.card_le_card_of_injOn (linkAt f)
      (fun i hi => edges_iff.mpr (a i (Finset.mem_range.mp hi))) (no_repeat s₁)
  have ns := (Nat.cast_le (α:=ℝ) |>.mpr n).trans (graph_size h.hn1 dp h.l.chosen)
  have clear (i) (_hi : i < W.length) (l : c.forest.Adj (f i) (f (i+1))) : m i = 0 := by
    obtain ⟨a,b⟩ := h.fixed _ _ l
    simp [m,τ,distE,a,b]
  have each (i) (hi : i < W.length) : m i ≤ C := by
    by_cases l : c.forest.Adj (f i) (f (i+1))
    · exact (clear i hi l).trans_le cc
    have nq : ¬ c.R.Adj (f i) (f (i+1)) := fun q => l (h.legal.sub q)
    simpa only [m,τ,activeTime,ite_eq_right nq] using cross _ _ (j i hi) l
  have cp := count_trail s₁ c.π.omitted m cc each (fun i hi n =>
    clear i hi (not_not.mp fun q => n (deleted_bill (c:=c) (j₁:=s(f i,f (i+1))) (a i hi) q)))
  have bound := cp.trans (mul_le_mul_of_nonneg_right h.legal.erased.size cc)
  have z : err P Q (f 0) s = 0 := by simpa only [f,Walk.getVert_zero] using zero
  have u := chain T h.fit p r hs hu f τ m z (fun i hi => h.landing (a i hi))
    (fun _ _ => le_rfl) (h.travel hs f s₁ a) bound
  have e : f W.length = y := W.getVert_length
  rw [e] at u
  exact u.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left ns _) (by norm_num)) p)
    _) (Real.exp_pos _).le)
end Duo

end
end CoulombR3.Section3.Restoration

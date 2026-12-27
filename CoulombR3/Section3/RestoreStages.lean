import CoulombR3.Section3.RestoreRemoved
import CoulombR3.Section3.RestoreBook
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 450000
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

namespace Basic
variable (g : Basic w B U M ε d Z D A η k b c T)
include g

lemma book {I : Finset (Sym2 H.verts)} {l : List (Move H.verts)} {u t : ℕ}
    (a : 0 ≤ Y) (h : Held P Q H Y) (m : H.Adj x y)
    (f : Book c.L c.R (rates B A (w.lo c.slot) (w.hi c.slot) H c.forest T.size T.l.one k) I u l t)
    (f' : Book c.L c.R (rates B A (w.lo c.slot) (w.hi c.slot) H c.forest T.size T.r.one k) I u l t)
    (mem : s(x,y) ∈ covered l) (timed : Timed H c.forest l c.req.sync) (t₁ : t ≤ w.J) :
    mild P Q x.val y.val η (w.ν (c.slot+1)) Y := by
  obtain ⟨j,hj,v,hv,mv,E,d₀,d₁⟩ := read_book f f' mem
  have jl := hj.trans_le t₁
  have vp : 0 < w.ν (c.slot+1) := (w.q (c.slot+1)).hnu_pos
  obtain ⟨p,q,_⟩ := g.slack' j jl
  have b₀ := (largest w c.slot j).trans g.large
  have hη : 0 < η := w.hβ.trans (w.hβγ.trans g.γsmall)
  have n₀ := g.hn1.le
  have n₁ : 1 ≤ P.N := T.l.size.symm ▸ n₀
  have n₂ : 1 ≤ Q.N := T.r.size.symm ▸ n₀
  cases v with
  | weak e =>
    have eq : s(x,y) = e := Finset.mem_singleton.mp mv
    subst e
    have a₀ : -w.lo c.slot j ≤ η := by linarith [g.tiny.1]
    exact g.light m a (le_trans d₀ (Real.rpow_le_rpow_of_exponent_le n₁ a₀))
      (le_trans d₁ (Real.rpow_le_rpow_of_exponent_le n₂ a₀))
  | ordinary e r =>
    have eq : s(x,y) = e := Finset.mem_singleton.mp mv
    subst e
    exact g.light m a (d₀.1.trans (Real.rpow_le_rpow_of_exponent_le n₁ b₀))
      (d₁.1.trans (Real.rpow_le_rpow_of_exponent_le n₂ b₀))
  | group W =>
    obtain ⟨C,l,sp,k₀⟩ := d₀ _ mv
    obtain ⟨C',l',s',_⟩ := d₁ _ mv
    have eq := circuit_unique g.legal.ac l.mem l.loop sp l'.mem l'.loop s'
    subst C'
    have d := (g.est j jl).chord C s(x,y) l l' k₀ (timed W hv _ mv C l.loop l.mem sp)
    refine chord_cost T a h m l.loop l.mem c.t ?_ (d.2.trans
      (Real.rpow_le_rpow_of_exponent_le n₀ (by linarith [g.tiny.1])))
    intro r u hu
    have q : c.forest.Adj r u := sp _ (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1
    have n : ¬ c.R.Adj r u := fun m =>
      (d.1 s(r,u) hu).1.not_ge (pair_low (e:=s(r,u)) g.l.pairs m)
    exact ⟨g.stamp (g.inc q),(g.away q n).1⟩

lemma cheap (a : 0 ≤ Y) (h : Held P Q H Y) (m : H.Adj x y) (no : ¬Live c x y) :
    mild P Q x.val y.val η (w.ν (c.slot+1)) Y := by
  by_cases f : c.forest.Adj x y
  · exact g.minor a (h x) (h y) f no
  have u := deleted_bill (c:=c) (j₁:=s(x,y)) m f
  have l := g.legal.erased.len
  rcases Finset.mem_union.mp u with o|r
  · exact g.book a h m g.acc.outer g.acc'.outer o g.legal.conv.outTime
      ((Nat.le_add_right ..).trans l)
  rcases Finset.mem_union.mp r with b|i
  · exact g.middle a (h x) (h y) m (by simpa using b)
  exact g.book a h m g.acc.inner g.acc'.inner i g.legal.conv.inTime l

end Basic

end
end CoulombR3.Section3.Restoration

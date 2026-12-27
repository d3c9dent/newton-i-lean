import CoulombR3.Section3.RestoreUniform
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

namespace Basic
variable (g : Basic w B U M ε d Z D A η k b c T)
include g

theorem primitives (cur : Curvature B) (c₀ : 0 ≤ C) (u : Uniform w B A C n)
    (a : 0 ≤ Y) (h : Held P Q H Y) :
    Residual B P Q H (combined w B (w.q c.slot) (C₀ U M) C D η (w.ν (c.slot+1)) Y n) := by
  let v := w.ν (c.slot+1)
  let F := firstFee w η v Y D n
  have f : 0 ≤ F := first_nn w _ _ a g.dp g.hn1
  have p := C₀_nn U g.mp
  have l := (paid B (w.q c.slot) p f a n (by positivity)).2
  have r := slow_nn (n:=n) B v c₀ f a
  intro x s hs t ht
  unfold combined
  by_cases active : ∃ y, Live c x y
  · obtain ⟨y,d⟩ := active
    have m : H.Adj x y := g.inc d.1
    have e := g.alone a h d
    have e' := g.alone a h (live_symm d)
    by_cases q : c.R.Adj x y
    · have val := g.fixed _ _ d.1
      simp only [activeTime,ite_eq_left q] at val
      have v₀ : 0 < v := (w.q (c.slot+1)).hnu_pos
      have low := u c.slot g.l.valid T g.l.phys g.r.phys _ (g.pair q)
      have b : c.L.anchor x ∈ common P Q := ⟨le_max_right ..,g.anchor x⟩
      exact (paired_difference cur g.fit c₀ f a (h y) m.ne e e' v₀ low b
        val.1 val.2 hs ht).trans (le_add_of_nonneg_left (add_nonneg f l))
    obtain ⟨x₁,x₂,x₃⟩ := g.listed d.1 q
    have b := (g.active d).resolve_left q
    obtain ⟨cost,tail,_⟩ := ((g.est 0 w.active).forest s(x.val,y.val) m (g.l.seen s(x,y) d.1) x₁ x₂ x₃).2 b
    have eq := g.away d.1 q
    have bill := bill_match T g.fit p f a (h x) (h y) m.ne e e' (g.stamp m) eq.1 eq.2
      cost (p:=w.q c.slot) tail
    exact (norm_le_norm_sub_add ..).trans ((add_le_add (e s hs t ht)
      ((bill_any T _ _ hs ht).trans bill)).trans (le_add_of_nonneg_right r))
  exact (g.solo a h (not_exists.mp active) hs ht).trans
    ((le_add_of_nonneg_right l).trans (le_add_of_nonneg_right r))

end Basic

end
end CoulombR3.Section3.Restoration

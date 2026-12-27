import CoulombR3.Section3.KickEmit
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

namespace Kick
variable {e : LocalEdge P} {F : PulseProfile P e.left e.right} {s a N : ℝ} {l : LocalTestParams}

lemma large_together (x : w.Prefixes B A P) (hn : 1 ≤ P.N)
    {f : LocalEdge P} (l : large B A e) (m : large B A f) (d : e.Adj f) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,adj,_⟩ := x.first
  have a : 1+w.p.deltaStar ≤ 7/10+7/10 := by
    have b := w.p.hlam_lt
    norm_num at b
    linarith [w.p.hdelta_lt]
  have r := P.hN
  have y := (adj _ _ d).trans (Real.rpow_le_rpow_of_exponent_le hn a)
  rw [Real.rpow_add r] at y
  exact y.not_gt (mul_lt_mul l m.le (by positivity) (lt_trans (by positivity) l).le)

lemma convert_large (x : w.Prefixes B A P) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (ap : 0 < A) {l r : Fin n} (h : l ≠ r) :
    large B A (labels hn hc s(l,r)) ↔ hard B A P l r := by
  rw [large,physical_price x hn hc ap h]; rfl

lemma unique_partner (x : w.Prefixes B A P) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (ap : 0 < A) {l r u : Fin n} (h : l ≠ r) (i : l ≠ u)
    (p : hard B A P l r) (q : hard B A P l u) : r = u := by
  by_contra j
  have s : 1 ≤ P.N := by rw [(physical x.first).size]; exact_mod_cast (by omega : 1 ≤ n)
  rw [hard, bulkWeight_symm] at p
  exact large_together x s ((convert_large x hn hc ap h.symm).mpr p) ((convert_large x hn hc ap i).mpr q)
    (shared hn hc h.symm i (by simp [h,Ne.symm j]))

lemma not_group {I : Finset (Sym2 H.verts)} {l : List (Move H.verts)} {j t : ℕ}
    {c : Scene H} {F : SimpleGraph H.verts} {e : Sym2 H.verts}
    (p : w.Prefixes B A P) (small : w.Tiny ε) (valid : i ≤ w.g) (pn : 1 ≤ P.N)
    (f : Book c.L c.R (rates B A (w.lo i) (w.hi i) H F hn hc k) I j l t)
    (mem : e ∈ covered l) (t₁ : t ≤ w.J) (u : large B A (PinMoment.edge H hn hc e)) :
    False := by
  obtain ⟨r,hr,v,_,mv,_,d₀,_⟩ := read_book f f mem
  have top0 : Restoration.top w ≤ 7/10 := by
    unfold Restoration.top; linarith [w.p.hnu_lt,w.hz,w.hu']
  cases v with
  | weak e' =>
    have eq : e = e' := Finset.mem_singleton.mp mv
    subst e'
    have a := (slack small valid (hr.trans_le t₁)).1
    have v : 0 < w.ν (i+1) := (w.q (i+1)).hnu_pos
    have m : -w.lo i r ≤ 7/10 := by linarith [small.1]
    exact u.not_ge (le_trans d₀ (Real.rpow_le_rpow_of_exponent_le pn m))
  | ordinary e' r' =>
    have eq : e = e' := Finset.mem_singleton.mp mv
    subst e'
    exact u.not_ge (le_trans d₀.1 (Real.rpow_le_rpow_of_exponent_le pn ((largest w i r).trans top0)))
  | group W =>
    obtain ⟨C,g,_,_⟩ := d₀ _ mv
    obtain ⟨f,h,ne,adj⟩ := beside (hn:=hn) (hc:=hc) g.loop g.mem
    exact large_together p pn u (lt_of_lt_of_le u (g.least f h ne)) adj

end Kick

end
end CoulombR3.Section3.TreeVolume

import CoulombR3.Section3.RestoreDuo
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

variable {p : LocalTestParams} {f g : LocalEdge P}
def focus (B : ExtendedBackground) (U : Pins.Calibration) (p : LocalTestParams)
    (f : LocalEdge P) :=
  f.initialScale ≤ P.N^(-(1/3:ℝ)+p.nu) ∨ matched B U p f

lemma separate (L : Lane P B U p A d M)
    (x : f.initialScale ≤ P.N^(-(1/3:ℝ)+p.nu)) (y : matched B U p g)
    (a : g.Adj f) : False := by
  obtain ⟨F,q,h⟩ := Lane.has_peak g y
  rw [← L.shared] at q
  have l := (L.tests.fusion f x).2.1
  have u := L.tests.angular_neighbors g F q h f a
  have n1 : 1 < P.N := by linarith [L.table.large]
  have h' := p.hlamStar_lt
  norm_num at h'
  have h₀ : p.lamStar < 1/3-5*p.nu := by linarith [p.hnu_lt,p.hlamStar_lo]
  exact (Real.rpow_lt_rpow_of_exponent_lt n1 h₀).not_ge (l.trans u)

lemma disjoint (L : Lane P B U p A d M) (a : focus B U p f) (b : focus B U p g) :
    ¬ f.Adj g := by
  intro h
  rcases a with x|x <;> rcases b with y|y
  · exact L.tests.fusion_matching _ x _ y h
  · exact separate L x y ⟨h.1.symm,by rcases h.2 with t|t|t|t <;> grind⟩
  · exact separate L y x h
  exact L.matching _ x _ y h

lemma live_symm (a : Live c x y) : Live c y x :=
  ⟨a.1.symm,a.2.imp (fun h => h.symm) (fun h => by rwa [Sym2.eq_swap])⟩

namespace Duo
variable (h : Duo w B U M ε d Z D A k b c T)
include h

lemma unique (L : Lane P B U (w.q c.slot) A d M) (a : Live c x y) (b : Live c x z) :
    y = z := by
  by_contra ne
  have p := disjoint L (h.local_edge a) (h.local_edge b)
  let f := edge H T.size T.l.one s(x,y)
  let g := edge H T.size T.l.one s(x,z)
  have lf : s(f.left,f.right) = s(x.val,y.val) :=
    labels_spec T.size T.l.one s(x.val,y.val)
      (by simpa using (show H.Adj x y from h.inc a.1).ne)
  have lg : s(g.left,g.right) = s(x.val,z.val) :=
    labels_spec T.size T.l.one s(x.val,z.val)
      (by simpa using (show H.Adj x z from h.inc b.1).ne)
  apply p
  change f.Adj g
  constructor
  · intro e
    rw [e,lg] at lf
    exact ne (Subtype.ext (by rcases Sym2.eq_iff.mp lf with q|q <;> grind))
  rcases Sym2.eq_iff.mp lf with q|q <;> rcases Sym2.eq_iff.mp lg with r|r <;> grind

lemma listed (f : c.forest.Adj x y) (np : ¬ c.R.Adj x y) :
    P.N^(-(1/3:ℝ)+w.ν (c.slot+1)) < (edge H T.size T.l.one s(x,y)).initialScale ∧
    Q.N^(-(1/3:ℝ)+w.ν (c.slot+1)) < (edge H T.size T.r.one s(x,y)).initialScale ∧
    (matched B U (w.q c.slot) (edge H T.size T.l.one s(x,y)) ↔
      matched B U (w.q c.slot) (edge H T.size T.r.one s(x,y))) :=
  ⟨pair_high h.l.pairs (h.inc f) np,pair_high h.r.pairs (h.inc f) np,
    (h.l.main _ f np).trans (h.r.main _ f np).symm⟩

end Duo

end
end CoulombR3.Section3.Restoration

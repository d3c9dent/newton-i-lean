import CoulombR3.Section3.CoordinatesWindow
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


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

structure Prepared (e : w.Tiny ε) (B : ExtendedBackground) (U : Pins.Calibration)
    (M d Z D A : ℝ) (k b n : ℕ) : Prop where
  large : 3 ≤ n
  hm : 1 ≤ M
  dp : 0 < D
  ap : 0 < A
  costs : ∀ i : Fin (w.g+1), Margin e U M D A n i (Nat.le_of_lt_succ i.isLt)
  bd : w.LocalOK B ε D Z A n
  fb : w.ExteriorOK B ε D Z A n
  grid : ∀ i ≤ w.g, w.Along B ε D Z (w.variation Z k b+2) A i n
  pin : w.Window B U M A d k n

theorem prepared (e : w.Tiny ε) (hm : w.Clocks B U M) (s : Pins.Slots w.g w.ν d) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, Prepared e B U M d Z D A k b n := by
  filter_upwards [local_ok B e,exterior_ok B e,along B e,eventually_gt_atTop 0] with Z l x y zp
  intro D dp du k b
  have pos : 1 ≤ w.variation Z k b+2 := by
    unfold variation Pins.variationCap
    linarith [Nat.cast_nonneg (α:=ℝ) (Pins.shifts w.g k b)]
  filter_upwards [self_mem_nhdsWithin,x D dp du,y D dp _ pos] with A ap xx yy
  have h : 0 < A := ap
  filter_upwards [eventually_ge_atTop 3,margins e hm.one h dp U,
    l D dp A h,xx,yy,window hm h s k] with n hn m ll p q f
  exact ⟨hn,hm.one,dp,h,m,ll,p,q,f⟩

structure Scene (H : Full n) where
  req : Pins.Request n
  t : Pins.Times n
  π : Plan H.verts
  R : SimpleGraph H.verts
  z : H.verts → H.verts
  r : H.verts → ℝ
  distinguished : Set (Sym2 (Fin n))
  strong : Set (Sym2 H.verts)

namespace Scene
variable (c : Scene H)

def forest := c.π.tree H.coe
def L := Tree.gauge c.forest c.R c.z c.t c.r
def slot := c.req.slot

structure Legal (w : Range) : Prop where
  ac : c.forest.IsAcyclic
  ass : Reduction.Blocks.Assignment c.forest c.z
  sub : c.R ≤ c.forest
  mt : Reduction.Blocks.Matching c.R
  erased : Omitted H c.R c.π (2*w.g:ℕ) w.J
  conv : Convention c.L c.forest c.π c.req.sync

lemma Legal.tree {c : Scene H} (s : c.Legal w) :
    Tree.Basis c.L c.forest c.R c.z c.t c.r :=
  Tree.basis s.ac s.ass s.sub s.mt c.t c.r
end Scene

end Range

end
end CoulombR3.Section3.Coordinates

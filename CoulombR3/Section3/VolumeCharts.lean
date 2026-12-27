import CoulombR3.Section3.VolumeDiameter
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
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

def Price (w : Coordinates.Range) (B : ExtendedBackground) (Z : ℝ) (k b : ℕ) :=
  2*cubeFee (2*w.g) (lengthFee w B Z k b)

structure Charts (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A : ℝ) (k b n : ℕ) : Prop where
  large : 3 ≤ n
  cur : Curvature B
  reg : ∀ (H : Full n) (c : Scene H), c.Legal w → ∀ y : State n,
    Regular (H:=H) c.L y (w.locus B U M ε d Z D A k (buffer w b) c y)
  restore : ∀ (H : Full n) (m : Mode H), ∃ C,
    Standard w B U M ε d Z D A (coarse w H m) C k (buffer w b) n

theorem charts (u : w.Clocks B U M) (cur : Curvature B) (e : w.Tiny ε) (s : Pins.Slots w.g w.ν d)
    (g : w.γ < Restoration.top w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
    Charts w B U M ε d Z D A k b n := by
  filter_upwards [Range.uniform e u s,Restoration.scales u e s g] with Z x y
  intro D dp du k b
  filter_upwards [self_mem_nhdsWithin,x D dp du k (buffer w b)] with A ap a
  filter_upwards [eventually_ge_atTop 3,a,y D dp A ap k (buffer w b)] with n hn j z
  exact ⟨hn,cur,j,z⟩

structure Raw (o : Orientation q) (r : Rows q x) (v : Times q) (c : Scene H)
    (s : ℝ) (P : GroupSystem n) (y : Phases H.verts) : Prop where
  equal : ∀ j, firm q x j → y j = observed P c j
  apart : ∀ u : Extra q x, cell s (y u.val) = cell s (truth o v P (r.bridge u))

def radius (w : Coordinates.Range) (H : Full n) (m : Mode H) :=
  boxScaleP0 n (coarse w H m)

lemma Charts.pos (a : Charts w B U M ε d Z D A k b n) (H : Full n) (m : Mode H) :
    0 < radius w H m :=
  boxScaleP0_pos (d:=coarse w H m) (by exact_mod_cast (show 0 < n from (by have := a.large; omega)))

end
end CoulombR3.Section3.TreeVolume

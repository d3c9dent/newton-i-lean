import CoulombR3.Section3.VolumeJoin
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

variable {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}


lemma Charts.bundle (a : Charts w B U M ε d Z D A k b n)
    (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (root : q.order.z x = x)
    (live : ForSlice w B U M ε d Z D A b₀ k b i q m o x use u F₀ S₀ R f g) :
    total B (q:=q) R f ≤ cap B ^ Fintype.card H.verts * Price w B Z k b *
      integrate (fun _ => volume) g := by
  have hg : Measurable (localI (q:=q) g) :=
    (mg.comp pack_measurable).lintegral_prod_right'
  have h : (∫⁻ y, ∫⁻ t, R.indicator f (y,t) ∂volume ∂samples B (Fin n)) =
      ∫⁻ t, ∫⁻ y, R.indicator f (y,t) ∂samples B (Fin n) :=
    lintegral_lintegral_swap (f:=fun y t => R.indicator f (y,t)) (mp.indicator mr).aemeasurable
  unfold localI at hg
  unfold total integrate
  rw [h,split_pins mg,← lintegral_const_mul _ hg]
  apply lintegral_mono
  intro v
  exact (a.join mr mp mg root live v).trans_eq (mul_assoc _ _ _).symm

end
end CoulombR3.Section3.TreeVolume

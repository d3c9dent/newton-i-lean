import CoulombR3.Section3.VolumePack
import CoulombR3.Section3.VolumeOriented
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

def slice (R : Set (State n × Times q)) (t : Times q) : Set (State n) :=
  (fun z => (z,t)) ⁻¹' R

def total (B : ExtendedBackground) (R : Set (State n × Times q)) (f : State n × Times q → ℝ≥0∞) :=
  ∫⁻ y, ∫⁻ t, R.indicator f (y,t) ∂volume ∂samples B (Fin n)

def localI (g : Config (Ed q) → ℝ≥0∞) (v : Times q) := ∫⁻ z, g (pack v z) ∂(volume.prod volume)

def ForSlice (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A b₀ : ℝ) (k b i : ℕ) (q : Branch H) (m : Mode H)
    (o : Orientation q) (x : H.verts) (use : Set (Ed q)) (u : Times q → H.verts → ℝ)
    (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts))
    (R : Set (State n × Times q)) (f : State n × Times q → ℝ≥0∞)
    (g : Config (Ed q) → ℝ≥0∞) :=
  ∀ y v, (y,v) ∈ R → ∃ P : GroupSystem n, history P 0 = y ∧
    Realizes w B U M ε d Z D A b₀ k b i q m v (u v) F₀ S₀ P ∧
    Fits o use v (scene q i v (u v) F₀ S₀) ∧
    ∀ z, Related o x use v (scene q i v (u v) F₀ S₀) (radius w H m) P z → f (y,v) ≤ g (pack v z)

lemma Charts.join (a : Charts w B U M ε d Z D A k b n)
    (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (root : q.order.z x = x)
    (live : ForSlice w B U M ε d Z D A b₀ k b i q m o x use u F₀ S₀ R f g) (v : Times q) :
    (∫⁻ y, R.indicator f (y,v) ∂samples B (Fin n)) ≤
      cap B ^ Fintype.card H.verts * (Price w B Z k b * localI g v) := by
  have p : Measurable (fun y => R.indicator f (y,v)) :=
    (mp.indicator mr).comp (measurable_id.prodMk measurable_const)
  apply exterior B H.verts p
  intro y
  let j := fun z : Phases H.verts => (fill y z,v)
  have jm : Measurable j := (fill_smooth y).continuous.measurable.prodMk measurable_const
  have h := jm mr
  have pg : Measurable (fun z => g (pack v z)) :=
    mg.comp (pack_measurable.comp (measurable_const.prodMk measurable_id))
  have eq : (fun z : Phases H.verts => R.indicator f (fill y z,v)) =
      (j ⁻¹' R).indicator (fun z => f (j z)) := by
    funext z; exact (Set.indicator_comp_right j).symm
  rw [eq,lintegral_indicator h]
  exact a.oriented (q:=q) (m:=m) (b₀:=b₀) (i:=i) (o:=o) (t₀:=u v) (v:=v) (a₀:=y) (use:=use)
    (F₀:=F₀) (S₀:=S₀) h (mp.comp jm) pg root (fun z h => live (fill y z) _ h)

end
end CoulombR3.Section3.TreeVolume

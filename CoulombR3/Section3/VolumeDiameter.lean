import CoulombR3.Section3.VolumeTruth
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

def lengthFee (w : Coordinates.Range) (B : ExtendedBackground) (Z : ℝ) (k b : ℕ) :=
  finalCost w B Z k (buffer w b) (3*2)

def measurements (q : Branch H) (i : ℕ) (v : Times q) (t₀ : H.verts → ℝ)
    (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts)) (a₀ : State n) (z : Phases H.verts) :=
  (scene q i v t₀ F₀ S₀).L.measure a₀ z

variable (a : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)
    (a' : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ Q)
    (j₀ : history P 0 = fill a₀ z₀) (j₁ : history Q 0 = fill a₀ z₁)
include a a' j₀ j₁

lemma agree (eq : (split q x (measurements q i v t₀ F₀ S₀ a₀ z₀)).1 =
    (split q x (measurements q i v t₀ F₀ S₀ a₀ z₁)).1) :
    ReadSame (scene q i v t₀ F₀ S₀) x P Q := by
  intro j u
  rw [← read_eq j₀ a.physical_copy a.fits,← read_eq j₁ a'.physical_copy a'.fits]
  exact congrFun eq (⟨j,u⟩ : Fixed q x)

lemma diameter (std : Standard w B U M ε d Z D A η C k (buffer w b) n)
    (cur : Curvature B)
    (eq : (split q x (measurements q i v t₀ F₀ S₀ a₀ z₀)).1 =
      (split q x (measurements q i v t₀ F₀ S₀ a₀ z₁)).1)
    (p : cells o r (boxScaleP0 n η) v P l) (p' : cells o r (boxScaleP0 n η) v Q l) :
    ‖(split q x (measurements q i v t₀ F₀ S₀ a₀ z₀)).2 -
      (split q x (measurements q i v t₀ F₀ S₀ a₀ z₁)).2‖ ≤ lengthFee w B Z k b * boxScaleP0 n η := by
  let c := scene q i v t₀ F₀ S₀
  have read := agree a a' j₀ j₁ eq
  obtain ⟨s,hn,hc,d₁,c₁⟩ := a.pay
  obtain ⟨_,_,hc',d₂,c₂⟩ := a'.pay
  let T := d₁.pairing d₂
  have u : Duo w B U M ε d Z D A k (buffer w b) c T :=
    ⟨s,d₁,d₂,c₁,c₂,pin_from_rows read s⟩
  have anchor (j : H.verts) : c.L.anchor j ∈ common P Q := ⟨le_max_right ..,u.anchor j⟩
  have pr := boxScaleP0_pos (d:=η) T.l.positive
  have h : Close P Q q.tree c (2*boxScaleP0 n η) := neighbouring a.sound pr p p'
  have br := uncast u (J:=q.tree) (fun y z m => a.visible s(y,z) m) h
  rw [←mul_assoc] at br
  have k₀ := std.compare cur u (anchor x) (read_root read r.start) a.span.2.1
    a.span.2.2.connected (by norm_num : 0 ≤ (3:ℝ)*2) br
  apply (pi_norm_le_iff_of_nonneg ((phase_nn P Q x _).trans (k₀ x _ (anchor x)))).mpr
  intro j
  have rt : q.order.blank.parent j = none := not_not.mp (not_or.mp j.property).2
  change ‖c.L.measure a₀ z₀ j.val - c.L.measure a₀ z₁ j.val‖ ≤ _
  rw [read_eq j₀ a.physical_copy a.fits,read_eq j₁ a'.physical_copy a'.fits,
    a.root_phase _ rt,a'.root_phase _ rt,Prod.norm_def]
  exact max_le ((k₀ j.val).x (anchor _)) ((le_add_of_nonneg_left (norm_nonneg _)).trans (k₀ j.val _ (anchor j.val)))

end
end CoulombR3.Section3.TreeVolume

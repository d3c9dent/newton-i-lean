import CoulombR3.Section3.VolumeKernel
import CoulombR3.Section3.VolumeOrientation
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

def split (q : Branch H) (x : H.verts) :
    Phases H.verts ≃ᵐ Phases (Fixed q x) × Phases (Extra q x) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => PhasePoint) (firm q x)

lemma preserves (q : Branch H) (x : H.verts) :
    MeasurePreserving (split q x) volume (volume.prod volume) :=
  measurePreserving_piEquivPiSubtypeProd (fun _ => volume) (firm q x)

def truth (o : Orientation q) (v : Times q) (P : GroupSystem n) (e : Ed q) :=
  segment P (o.child e).val (o.father e).val (v e)
def cells (o : Orientation q) (r : Rows q x) (s : ℝ) (v : Times q) (P : GroupSystem n)
    (l : Extra q x → Cell) :=
  ∀ u, cell s (truth o v P (r.bridge u)) = l u

lemma reverse (P : GroupSystem n) (y z : Fin n) (t : ℝ) :
    segment P z y t = -segment P y z t := by
  unfold Restoration.segment
  rw [← neg_sub]
  simp [castPin,add_comm]
  rw [←smul_neg,neg_sub]

lemma neighbouring (h : q.order.Sound w) (p : 0 < s) (a : cells o r s v P l)
    (b : cells o r s v Q l) :
    Close P Q q.tree (scene q i v t₀ F₀ S₀) (2*s) := by
  intro y z m f
  let e : Ed q := ⟨s(y,z),m⟩
  obtain ⟨j,g⟩ := r.surj h e f
  have ne := cell_near p ((a j).trans (b j).symm)
  rw [g] at ne
  have te : (scene q i v t₀ F₀ S₀).t s(y.val,z.val) = v e := put_eq v e
  rw [te]
  unfold truth at ne
  rcases Sym2.eq_iff.mp (show s(y,z) = s(o.child e,o.father e) from o.names e) with
    ⟨y₀,z₀⟩|⟨y₀,z₀⟩
  · rw [y₀,z₀]; exact ne
  rw [y₀,z₀,reverse P,reverse Q,neg_sub_neg,norm_sub_rev]; exact ne

namespace Realizes
variable (a : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)
include a

lemma fits : (scene q i v t₀ F₀ S₀).L.Fits P.t₁ := by
  obtain ⟨s,_,_,h,_⟩ := a.pay
  exact s.tree.fits a.physical_copy.nn (fun i v => (h.anchors i v).2)
    (fun _ _ m => h.times _ (a.span.2.1 (a.span.1 m)))

lemma root_phase (j) (h : q.order.blank.parent j = none) :
    let c := scene q i v t₀ F₀ S₀
    observed P c j = history P (c.L.anchor j) j := by
  intro c
  obtain ⟨s,_,_,d,_⟩ := a.pay
  have p : c.L.parent j = none := h
  have z := (d.anchors _ (s.tree.root_iff.mp p)).1
  have n : min (c.L.clock j) 0 = 0 := min_eq_right ((s.tree.root_time p).symm ▸ z)
  unfold observed
  rw [c.L.root p]
  simp [castPin,n]

end Realizes

end
end CoulombR3.Section3.TreeVolume

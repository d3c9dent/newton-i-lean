import CoulombR3.Section3.VolumeProject
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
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

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

variable {v : Times q}
def buffer (w : Coordinates.Range) (b : ℕ) := b+2*w.g

def scene (q : Branch H) (i : ℕ) (v : Times q) (t₀ : H.verts → ℝ)
    (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts)) :=
  q.order.scene i (putTimes q v) t₀ F₀ S₀

def Realizes (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A b₀ : ℝ) (k b i : ℕ) (q : Branch H) (m : Mode H) (v : Times q)
    (t₀ : H.verts → ℝ) (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts)) (P : GroupSystem n) :=
  ∃ t, project q t = v ∧ recorded w B U M ε d Z D A b₀ k b i q m t t₀ F₀ S₀ P

namespace Realizes
variable (u : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)
include u

lemma sound : q.order.Sound w := by
  obtain ⟨_,_,_,_,_,g,_⟩ := u
  exact g.gen.sound

lemma physical_copy : Physical P := by
  obtain ⟨_,_,_,_,r,_⟩ := u
  exact physical r.phys.first

lemma span : q.order.forest ≤ q.tree ∧ q.tree ≤ H.coe ∧ q.tree.IsTree := by
  obtain ⟨_,_,_,_,_,g,_⟩ := u
  exact ⟨g.sub.1,g.sub.2,g.tree⟩

lemma number : q.order.π.omitted.card ≤ 2*w.g := by
  exact_mod_cast u.sound.drop.size

lemma visible (j : Sym2 H.verts) (a : j ∈ q.tree.edgeSet) :
    -1 ≤ putTimes q v (embedEdge H j) := by
  have r := edgeSet_mono u.span.2.1 a
  obtain ⟨t,h,_,_,_,_,f⟩ := u
  rw [← put_back h _ a]
  exact f.valid.lower _ (embedded (edges_iff.mpr r))

theorem pay :
    let c := scene q i v t₀ F₀ S₀
    c.Legal w ∧ ∃ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
      Data w B U M ε d Z D A k (buffer w b) c hn hc ∧ Account w B A k c hn hc := by
  intro c
  have ct : (changeSet q).card ≤ 2*w.g := Finset.card_image_le.trans u.number
  have obs := u.visible
  obtain ⟨t,h,hn,hc,r,g,f⟩ := u
  obtain ⟨s,a⟩ := g.gen.record.legal g.gen.sound i (putTimes q v) t₀ F₀ S₀
  have ext := through h g.sub.1 f.valid
  have lim := ext.upper (physical r.phys.first).nn
  refine ⟨s,hn,hc,⟨r.phys,r.clean,r.chosen,f.dist,g.gen.pairs,f.main,r.slot,ext,
    (fun j m => obs _ (edgeSet_mono g.sub.1 m)),?_,
    g.gen.record.range g.gen.sound (physical r.phys.first).nn lim f.roots,f.extra⟩,a⟩
  have z : P.t₁ ≤ B.T := (prefix_info r.phys.first).2.2.2
  have u := change_tracks f.tracks (changeSet q) B.hT.le
    (fun j m => ⟨(f.valid.time j m).1.2.trans z,(lim j m).trans z⟩) (change_off h g.sub.1)
  intro l y a m
  refine (u l y a m).trans (mul_le_mul_of_nonneg_right ?_ B.hT.le)
  change w.variation Z k b + 2*(changeSet q).card ≤ w.variation Z k (buffer w b)
  have nn : ((changeSet q).card:ℝ) ≤ ((2*w.g:ℕ):ℝ) := by exact_mod_cast ct
  unfold Range.variation Pins.variationCap Pins.shifts buffer
  push_cast at nn ⊢
  linarith only [nn]

end Realizes

end
end CoulombR3.Section3.TreeVolume

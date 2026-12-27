import CoulombR3.Section3.RestoreShear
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

variable {q q' : Branch H} {m m' : Mode H} {b₀ : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}

def recorded (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A b₀ : ℝ) (k b i : ℕ) (q : Branch H) (m : Mode H) (t : Pins.Times n)
    (t₀ : H.verts → ℝ) (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts)) (P : GroupSystem n) :=
  ∃ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    Request w B A ε D Z b₀ k i hn hc m ∧ Result w B A k i hn hc m q ∧
    Measurements w B U A M d Z k b i hn hc q t t₀ F₀ S₀

lemma combine (l : recorded w B U M ε d Z D A b₀ k b i q m t t₀ F₀ S₀ P)
    (r : recorded w B U M ε d Z D A b₀ k b i q' m' t t₀ F₀ S₀ Q)
    (same : q.order = q'.order)
    (reading : ReadSame (q.order.scene i t t₀ F₀ S₀) x P Q) :
    ∃ T : Twin P Q, Duo w B U M ε d Z D A k b (q.order.scene i t t₀ F₀ S₀) T := by
  obtain ⟨hn,hc,a,b,f⟩ := l
  obtain ⟨hn',hc',a',b',f'⟩ := r
  obtain ⟨s,d,e⟩ := Range.check b a f
  obtain ⟨_,d',e'⟩ := Range.check b' a' f'
  rw [← same] at d' e'
  exact ⟨⟨hn,physical a.phys.first,physical a'.phys.first⟩,s,d,d',e,e',pin_from_rows reading s⟩

def Stronger (w : Coordinates.Range) (B : ExtendedBackground) (Z η K : ℝ)
    (k b i : ℕ) (H : Full n) (P Q : GroupSystem n) :=
  let L := finalCost w B Z k b (3*K)
  Held P Q H (L * boxScaleP0 n η) ∧ Residual B P Q H
    (aim η (w.ν (i+1)) (L * boxScaleP0 n η) n)

theorem Standard.restore (s : Standard w B U M ε d Z D A η C k b n)
    (cur : Curvature B) {K : ℝ} (kp : 0 ≤ K)
    (l : recorded w B U M ε d Z D A b₀ k b i q m t t₀ F₀ S₀ P)
    (r : recorded w B U M ε d Z D A b₀ k b i q' m' t t₀ F₀ S₀ Q)
    (same : q.order = q'.order)
    (root : q.order.z x = x)
    (reading : ReadSame (q.order.scene i t t₀ F₀ S₀) x P Q)
    (close : Close P Q q.tree (q.order.scene i t t₀ F₀ S₀) (K*boxScaleP0 n η)) :
    Stronger w B Z η K k b i H P Q := by
  obtain ⟨T,h⟩ := combine l r same reading
  obtain ⟨_,_,_,build,f⟩ := l
  have a : (q.order.scene i t t₀ F₀ S₀).L.anchor x ∈ common P Q :=
    ⟨le_max_right ..,h.anchor x⟩
  have z := read_root reading (h.legal.tree.root_iff.mpr root)
  have br := uncast h (J:=q.tree) (fun _ _ m => f.valid.lower _ (build.sub.2 m)) close
  rw [← mul_assoc] at br
  have p : 0 ≤ 3*K := by positivity
  exact ⟨s.compare cur h a z build.sub.2 build.tree.connected p br,
    s.pay cur h a z build.sub.2 build.tree.connected p br⟩

end
end CoulombR3.Section3.Restoration

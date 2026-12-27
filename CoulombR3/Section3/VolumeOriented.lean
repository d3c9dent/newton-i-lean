import CoulombR3.Section3.VolumeConvention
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

variable {S : Set (Phases H.verts)} {p : Phases H.verts → ℝ≥0∞}
    {use : Set (Ed q)} {g : Phases (Ed q) × PhasePoint → ℝ≥0∞}

/-- Fixed exterior and fixed assigned tree times, already in child-minus-parent
coordinates. The two histories used for comparison may have different omitted
times. -/
theorem Charts.oriented (a : Charts w B U M ε d Z D A k b n)
    (hS : MeasurableSet S) (hp : Measurable p) (hg : Measurable g)
    (root : q.order.z x = x)
    (live : ∀ z ∈ S, ∃ P : GroupSystem n, history P 0 = fill a₀ z ∧
      Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P ∧
      Fits o use v (scene q i v t₀ F₀ S₀) ∧
      ∀ y, Related o x use v (scene q i v t₀ F₀ S₀) (radius w H m) P y → p z ≤ g y) :
    (∫⁻ z in S, p z) ≤ Price w B Z k b * ∫⁻ y, g y ∂(volume.prod volume) := by
  rcases S.eq_empty_or_nonempty with l|⟨z,hz⟩
  · simp [l]
  obtain ⟨_,_,u,_⟩ := live z hz
  obtain ⟨r⟩ := rows u.sound u.span.1 u.span.2.2 root
  have h := decode_preserves o r use v
  rw [← h.lintegral_comp hg]
  refine a.slice (q:=q) (m:=m) (b₀:=b₀) (i:=i) (o:=o) (r:=r) (t₀:=t₀) (v:=v) (a₀:=a₀)
    (F₀:=F₀) (S₀:=S₀) hS hp (hg.comp h.measurable) ?_
  intro y hy
  obtain ⟨P,d,a,f,b⟩ := live y hy
  exact ⟨P,d,a,fun _ e => b _ (e.related a f)⟩

end
end CoulombR3.Section3.TreeVolume

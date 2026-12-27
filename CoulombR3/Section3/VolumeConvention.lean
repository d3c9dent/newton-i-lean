import CoulombR3.Section3.VolumeAlign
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

variable {use : Set (Ed q)}

lemma Raw.related (z : Raw o r v (scene q i v t₀ F₀ S₀) s P z₀)
    (a : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)
    (fit : Fits o use v (scene q i v t₀ F₀ S₀)) :
    Related o x use v (scene q i v t₀ F₀ S₀) s P (decode o r use v z₀) := by
  let c := scene q i v t₀ F₀ S₀
  constructor
  · exact (z.equal x (.inl rfl)).trans (a.root_phase x r.start)
  · intro e he
    have cl := clocks a.sound o r e he a.pay.1
    have eq := align a.sound o r e he z
    change adjust o r use v e (z₀ (r.row e)) = _
    simp only [adjust,ite_eq_right (show ¬lost q e from not_not.mpr he),eq]
    unfold datum
    by_cases h : e.val ∈ q.order.R.edgeSet
    · rw [ite_eq_left h] at cl
      have pos : 0 ≤ c.L.anchor (o.child e) := le_max_right ..
      have same : c.L.anchor (r.row e) = c.L.anchor (o.child e) := by
        unfold Layout.anchor
        change c.L.clock (r.row e) = c.L.anchor (o.child e) at cl
        rw [cl,max_eq_left pos]; rfl
      rw [cl,cast_zero _ pos,same]
      by_cases u : e ∈ use
      · simp only [c,u,h,↓reduceIte,not_true_eq_false,true_and,fit _ u h]
        rfl
      simp [u,h,c]
    rw [ite_eq_right h] at cl
    simp only [h,false_and,↓reduceIte,Layout.anchor,cl]
    rfl
  intro e h
  obtain ⟨j,rfl⟩ := r.surj a.sound e h
  change cell s (adjust o r use v (r.bridge j) (z₀ (r.row _))) = _
  rw [adjust,ite_eq_left h,r.at_bridge]
  exact z.apart j

end
end CoulombR3.Section3.TreeVolume

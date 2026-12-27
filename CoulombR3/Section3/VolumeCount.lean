import CoulombR3.Section3.VolumeSubset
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


variable {τ : State n → ℝ}

variable (r₁ : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)

include r₁ in
theorem Realizes.count {I : Type} [Fintype I] (use : Set (Ed q)) (e : I → Ed q)
    (h : Injective e) :
    taxCount F₀ q use e ≤ w.g := by
  obtain ⟨_,hn,hc,t,_⟩ := r₁.pay
  have n₀ : 1 ≤ P.N := by rw [r₁.physical_copy.size]; linarith [r₁.size]
  have k := pair_count n₀ (u:=w.p.nu) w.start.ge t.chosen
  apply le_trans _ k
  let I₀ := Finset.univ.filter fun i => discounted F₀ q use (e i)
  let j := fun i => (e i).val
  have le : I₀.image j ⊆ edges (Pins.pairs H (labels hn hc) w.p.nu) := by
    intro a h'
    obtain ⟨i,y,rfl⟩ := Finset.mem_image.mp h'
    have l := ((Finset.mem_filter.mp y).2).2.1
    have a₀ := (r₁.tags hn hc _).mp l
    have sub := edgeSet_mono r₁.span.2.1 (e i).property
    by_contra v
    exact (pair_high (H:=H) (hn:=hn) (hc:=hc) (v:=w.p.nu)
      (e:=(e i).val) rfl sub (fun g => v (edges_iff.mpr g))).not_ge a₀
  have c := Finset.card_le_card le
  rw [Finset.card_image_of_injective _ (show Injective j from Subtype.val_injective.comp h)] at c
  exact c

end
end CoulombR3.Section3.TreeVolume

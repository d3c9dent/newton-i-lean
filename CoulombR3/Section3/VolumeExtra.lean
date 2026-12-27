import CoulombR3.Section3.VolumeShift
import CoulombR3.Section3.VolumeCount
import CoulombR3.Section3.VolumeExtraPrice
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
lemma Realizes.retime (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (j : Ed q) (no : label q j ∉ q.order.paths)
    (a : ((labels hn hc (label q j)).dStar B.Tbar).real univ ≤ P.N^(-(w.q i).a/2))
    (y : s ∈ Pins.domain B (labels hn hc (label q j))) :
    Realizes w B U M ε d Z D A b₀ k (b+1) i q m (update v j s) t₀ F₀ S₀ P := by
  have ends := r₁.ends
  obtain ⟨t,h,_,_,req,res,c⟩ := r₁
  refine ⟨update t (label q j) s,?_,hn,hc,req,res,measurements_shift c ends no a y⟩
  subst v
  funext e
  change update t (label q j) s (label q e) = _
  by_cases g : e = j
  · subst e; rw [update_self, update_self]
  rw [update_of_ne ((label_injective q).ne g),update_of_ne g]
  rfl

theorem Survey.vol_extra (a : Survey w B U M ε d Z D A k b n)
    (ap : 0 < A) (j : Ed q)
    (mt : Measurable τ) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (root : q.order.z x = x)
    (live : Admitted w B U M ε d Z D A b₀ k b i q m o x use u F₀ S₀ τ R f g) :
    paymentD B A τ o j R f ≤ ENNReal.ofReal (A*Real.log n) *
      (cap B ^ Fintype.card H.verts * Price w B Z k b *
      (expense q (bridgeCost w B A n (coarse w H m)) * integrate (laws w B U A q m F₀ use) g)) :=
  (paymentD_le ap j live).trans (mul_le_mul_right (a.vol mt mr mp mg root live) _)

end
end CoulombR3.Section3.TreeVolume

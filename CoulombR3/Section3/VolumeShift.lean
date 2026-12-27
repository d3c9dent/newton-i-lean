import CoulombR3.Section3.CoordinatesRequest
import CoulombR3.Section3.VolumeVariation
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

open Replay Reduction.Blocks Coordinates.Range
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

variable {j₀ : Sym2 (Fin n)} {s : ℝ} {S : Set (Sym2 (Fin n))}
    {f : Sym2 (Fin n) → LocalEdge P}

lemma stamp_shift (H : Full n) (B : ExtendedBackground) (hn : 3 ≤ (n:ℝ))
    (t : Pins.Times n) (j : Sym2 (Fin n)) (s : ℝ) :
    |stampVariation (Pins.restamp H (Pins.bins _ B.T hn) (update t j s)) -
      stampVariation (Pins.restamp H (Pins.bins _ B.T hn) t)| ≤ 2 := by
  refine stampVariation_update_diff_le_two (Pins.restamp H (Pins.bins _ B.T hn) t)
    (Pins.restamp H (Pins.bins _ B.T hn) (update t j s)) j rfl ?_
  intro e h
  simp [Pins.restamp,update_of_ne h]

lemma shift (a : Admissible w B U M d A k i t S H f)
    (no : j₀ ∉ S) (x : ((f j₀).dStar B.Tbar).real univ ≤ P.N^(-(w.q i).a/2))
    (y : s ∈ Pins.domain B (f j₀)) :
    Admissible w B U M d A k i (update t j₀ s) S H f := by
  refine ⟨a.gap,?_,?_⟩
  · intro j h
    by_cases q : j = j₀
    · subst j
      rw [update_self]
      exact ⟨y,.inr ⟨no,x⟩⟩
    rw [update_of_ne q]
    exact a.time j h
  intro j m o v g
  rw [update_of_ne (show j ≠ j₀ from fun e => no (e ▸ v))]
  exact a.interior j m o v g

lemma measurements_shift (a : Measurements w B U A M d Z k b i hn hc q t t₀ F₀ S₀)
    (endT : P.t₁ ≤ B.T) (no : j₀ ∉ q.order.paths)
    (x : ((labels hn hc j₀).dStar B.Tbar).real univ ≤ P.N^(-(w.q i).a/2))
    (y : s ∈ Pins.domain B (labels hn hc j₀)) :
    Measurements w B U A M d Z k (b+1) i hn hc q (update t j₀ s) t₀ F₀ S₀ := by
  have l := shift a.valid no x y
  refine ⟨a.dist,a.main,l,?_,a.roots,a.extra⟩
  have t := change_tracks a.tracks {j₀} B.hT.le
    (fun j m => ⟨(a.valid.time j m).1.2.trans endT,(l.time j m).1.2.trans endT⟩)
    (fun j _ e => update_of_ne (by simpa using e) _ _)
  rw [show w.variation Z k (b+1) = w.variation Z k b + 2*({j₀} : Finset _).card by
    simp [Range.variation,Pins.shifts,Pins.variationCap]; ring]
  exact t

end
end CoulombR3.Section3.TreeVolume

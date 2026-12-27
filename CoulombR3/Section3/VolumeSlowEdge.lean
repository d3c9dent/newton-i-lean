import CoulombR3.Section3.VolumeSlow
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
variable {z₂ : Phases (Ed q) × PhasePoint}

def slowMeasure (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (n : ℕ) :=
  slowPin B.Tbar B.T n w.p.nu (slowRad U (sizeR w B))

lemma Mark.slow_span {N R ν : ℝ} {z z' : PhasePoint} (m : Mark N R z)
    (l : compactSlow U N ν ‖z.1‖ (scale N z))
    (p : ‖z'.1‖ ≤ (1+R)*‖z.1‖) (a : ‖z'.2‖ ≤ R*scale N z) :
    ‖z'.1‖ + ‖z'.2‖ ≤ slowRad U R * slowScale N ν := by
  have r := m.rpos
  calc
    _ ≤ (1+R)*(R*scale N z) + R*scale N z :=
      add_le_add (p.trans (mul_le_mul_of_nonneg_left m.rq (by positivity))) a
    _ = (R+2)*R*scale N z := by ring
    _ ≤ (R+2)*R*(U.Cq*slowScale N ν) :=
      mul_le_mul_of_nonneg_left l.2 (by positivity)
    _ = _ := by unfold slowRad; ring

namespace Realizes
include r₁

lemma slow_mark (a : Charts w B U M ε d Z D A k b n) (bound : Bounded w B A n)
    (o : Orientation q) (j : Ed q) (h : tagged F₀ q j) {t : ℝ} (ht : t ∈ Icc 0 P.t₁) :
    let z := phaseDiff P (o.child j) (o.father j) t
    Mark P.N (sizeR w B) z ∧ compactSlow U P.N w.p.nu ‖z.1‖ (scale P.N z) :=
  ⟨mark_of_ranges (by rw [r₁.physical_copy.size]; exact r₁.size)
    (bound P r₁.prefixes _ _ (o.ne j) _ ht),r₁.fusion a o j h ht⟩

lemma slow_edge (a : Charts w B U M ε d Z D A k b n) (bound : Bounded w B A n)
    (g : SlowOK U n (sizeR w B) w.p.nu B.T B.Tbar A)
    (r : τ (history P 0) = P.t₁)
    (rel : Related o x use v (scene q i v t₀ F₀ S₀) (radius w H m) P z₂)
    (j : Ed q) (h : tagged F₀ q j) :
    priceAt B A τ o j (history P 0,v) ≤ ENNReal.ofReal (n:ℝ)⁻¹ *
      slowMeasure w B U n (v j,z₂.1 j) := by
  rcases lt_or_ge P.t₁ (v j) with l|l
  · rw [r₁.late_price r o j l]; exact bot_le
  have ap := (a.restore H m).choose_spec.ap
  rw [r₁.actual_price r o j l,slowMeasure,slowPin,← r₁.physical_copy.size]
  simp only [truth,Restoration.segment,pre_cast]
  apply mul_le_mul_right
  let z := phaseDiff P (o.child j) (o.father j) (pin (v j))
  change rate P.N B.Tbar (blockLen B.T P.N) A P.t₁ (v j,z) ≤ _
  by_cases y : rate P.N B.Tbar (blockLen B.T P.N) A P.t₁ (v j,z) = 0
  · rw [y]; exact bot_le
  obtain ⟨m₀,c⟩ := r₁.slow_mark a bound o j h
    (show pin (v j) ∈ Icc 0 P.t₁ from ⟨le_max_right ..,max_le l r₁.physical_copy.nn⟩)
  obtain ⟨time,u,k⟩ := m₀.cast_bound y r₁.ends B.hT B.hTbar
  have b : (v j,z₂.1 j) ∈ slowBox B.Tbar B.T P.N w.p.nu (slowRad U (sizeR w B)) := by
    refine ⟨time,?_⟩
    dsimp only
    rw [rel.kept j (r₁.distinguished a o j h),datum]
    split
    · let t := (scene q i v t₀ F₀ S₀).L.anchor (o.child j)
      obtain ⟨m₁,r⟩ := r₁.slow_mark a bound o j h (show t ∈ Icc 0 P.t₁ from
        ⟨le_max_right ..,r₁.fits _⟩)
      exact m₁.slow_span r (le_mul_of_one_le_left (norm_nonneg _) (by linarith [m₁.rad])) m₁.uq
    exact m₀.slow_span c u k
  rw [ite_eq_left b]
  exact m₀.slow B.hT B.hTbar ap (by rw [r₁.physical_copy.size]; exact g) c _ _
end Realizes

end
end CoulombR3.Section3.TreeVolume

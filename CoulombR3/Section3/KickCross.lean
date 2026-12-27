import CoulombR3.Section3.KickFree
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

open Kick
variable {z₂ : Phases (Ed q) × PhasePoint} {j₀ i₀ : Fin n}
variable (lit : Light w B U M ε d Z D A C k b n)
    (rel : Related o x use v (scene q i v t₀ F₀ S₀) (TreeVolume.radius w H m) P z₂)

def slip (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (N : ℝ) :=
  (2+3*slowRad U (sizeR w B))*slowScale N w.p.nu

lemma slip_sides (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (p : 1 ≤ (n:ℝ)) (H : Full n) (m : Mode H) :
    2*TreeVolume.radius w H m ≤ slip w B U n ∧
    3*(slowRad U (sizeR w B)*slowScale n w.p.nu) ≤ slip w B U n := by
  have x : TreeVolume.radius w H m ≤ slowScale n w.p.nu :=
    (radius_small p w H m).2.trans
      (Real.rpow_le_rpow_of_exponent_le p (le_add_of_nonneg_right w.p.hnu_pos.le))
  have h : 0 ≤ sizeR w B := zero_le_one.trans (boundsR _ _).1
  have y : 0 ≤ U.Cq := zero_le_one.trans U.hq
  have z : 0 ≤ slowRad U (sizeR w B) := by unfold slowRad; positivity
  have e : 0 ≤ slowScale n w.p.nu := Real.rpow_nonneg (by positivity) _
  unfold slip
  constructor <;> linarith [mul_nonneg z e]

lemma cast_one {u : ℝ} (h : -1 ≤ u) (p : PhasePoint) : ‖castPin u p‖ ≤ 2*‖p‖ := by
  have a : |min u 0| ≤ 1 := abs_le.mpr ⟨le_min h (by norm_num),(min_le_right ..).trans zero_le_one⟩
  have e : ‖min u 0 • p.2‖ ≤ ‖p‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) a).trans (norm_snd_le _)
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_add_le ..).trans (by rw [two_mul]; exact add_le_add (norm_fst_le _) e)
  exact (norm_snd_le p).trans (by linarith [norm_nonneg p])

namespace Realizes
include r₁

lemma clock (j : Ed q) : v j ∈ Icc (-B.Tbar) P.t₁ := by
  have a := embedded (edges_iff.mpr (edgeSet_mono r₁.span.2.1 j.property))
  obtain ⟨t,h,_,_,_,_,g⟩ := r₁
  have b := (g.valid.time (label q j) a).1
  rw [←congrFun h j]
  exact ⟨(neg_le_neg (min_le_left ..)).trans b.1,b.2⟩

lemma timing (j : Ed q) : v j ∈ Kick.span B ∧ -1 ≤ v j ∧ pin (v j) ∈ Icc 0 P.t₁ := by
  have t := r₁.clock j
  exact ⟨⟨t.1,t.2.trans r₁.ends⟩,(neg_le_neg (B.hTbar_le.trans B.hT_le_one)).trans t.1,
    le_max_right ..,max_le t.2 r₁.physical_copy.nn⟩

include lit in
lemma slow_size (o : Orientation q) (j : Ed q) (p : tagged F₀ q j) {s : ℝ}
    (h : s ∈ Icc 0 P.t₁) :
    ‖point (H:=H) P (o.child j) (o.father j) s‖ ≤ slowRad U (sizeR w B)*slowScale n w.p.nu := by
  obtain ⟨u,b⟩ := r₁.slow_mark lit.view.chart lit.view.bound o j p h
  have l := u.slow_span b (le_mul_of_one_le_left (norm_nonneg _) (by linarith [u.rad])) u.uq
  rw [←r₁.physical_copy.size,Prod.norm_def]
  exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans l

include lit rel in
lemma crossing (j : Ed q) :
    ‖z₂.1 j - truth o v P j‖ ≤ slip w B U n := by
  have p : 1 ≤ (n:ℝ) := by linarith [r₁.size]
  have h := slip_sides w B U p H m
  have a : 0 < TreeVolume.radius w H m := by unfold TreeVolume.radius; apply boxScaleP0_pos; linarith
  by_cases e : lost q j
  · exact (cell_near a (rel.free j e)).trans h.1
  rw [rel.kept j (not_not.mp e),datum]
  split
  · rename_i b
    have t := r₁.timing j
    have g := r₁.pair_tag j b.1
    apply (norm_sub_le ..).trans
    have x := r₁.slow_size lit o j g t.2.2
    have y := r₁.slow_size lit o j g (show (scene q i v t₀ F₀ S₀).L.anchor (o.child j) ∈
      Icc 0 P.t₁ from ⟨le_max_right ..,r₁.fits _⟩)
    refine le_trans (add_le_add y ((cast_one t.2.1 _).trans (mul_le_mul_of_nonneg_left x (by norm_num)))) ?_
    linarith [h.2]
  rw [sub_self,norm_zero]
  exact (by positivity : 0 ≤ 2*TreeVolume.radius w H m).trans h.1
end Realizes

end
end CoulombR3.Section3.TreeVolume

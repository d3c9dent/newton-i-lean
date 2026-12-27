import CoulombR3.Section3.KickShrink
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

variable {L : RoughSpatialField} {F₁ : H.verts → ℝ → R3}
    {Y₁ : ∀ y, RoughLeg (Kick.span B) L.value (F₁ y)}
variable (run₁ : Played B P A C x o v z₂ L F₁ Y₁ ((scene q i v t₀ F₀ S₀).L.anchor x))

def actual (P : GroupSystem n) (i : Fin n) (t : ℝ) :=
  castPin t (history P (pin t) i)

include r₁ lit rel run₁ in
theorem Played.roughaccurate (a : Accurate w B A P) (d₁ : Fine w B U Z D k b n)
    (y : H.verts) (s : ℝ) (hs : s ∈ Icc (-B.Tbar) P.t₁) :
    ‖(actual P y s).1-(Y₁ y).x s‖ + ‖(actual P y s).2-(Y₁ y).v s‖ ≤ allowance n := by
  have m : pin s ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le hs.2 r₁.physical_copy.nn⟩
  have p := Played.reach r₁ lit rel run₁ a m y
  have c := free_leg (Y₁ y) run₁.field (run₁.signal y) (show s ∈ Kick.span B from
    ⟨hs.1,hs.2.trans r₁.ends⟩)
  have low : -1 ≤ s := (neg_le_neg (B.hTbar_le.trans B.hT_le_one)).trans hs.1
  have b : |min s 0| ≤ 1 := abs_le.mpr ⟨le_min low (by norm_num),(min_le_right ..).trans zero_le_one⟩
  let z := history P (pin s) y - Kick.path (Y₁ y) (pin s)
  change ‖(actual P y s - Kick.path (Y₁ y) s).1‖ + ‖(actual P y s - Kick.path (Y₁ y) s).2‖ ≤ _
  rw [c,actual,←cast_sub]
  change ‖z.1+min s 0 • z.2‖+‖z.2‖ ≤ _
  have f : ‖min s 0 • z.2‖ ≤ ‖z.2‖ := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) b
  change ‖z.1‖ + ‖z.2‖ ≤ _ at p
  exact (add_le_add (norm_add_le ..) le_rfl).trans (by linarith only [f,p,d₁.1,norm_nonneg z.1])

include r₁ lit rel run₁ in
lemma Played.close (a : Accurate w B A P) (d₁ : Fine w B U Z D k b n) (y : H.verts)
    (hs : s ∈ Icc 0 P.t₁) :
    ‖history P s y - Kick.path (Y₁ y) s‖ ≤ allowance n := by
  rw [Prod.norm_def]
  have p := Played.roughaccurate r₁ lit rel run₁ a d₁ y s
    ⟨(neg_nonpos.mpr B.hTbar.le).trans hs.1,hs.2⟩
  rw [actual,cast_zero _ hs.1,pin,max_eq_left hs.1] at p
  exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans p

include r₁ lit in
lemma Realizes.bounded (y : H.verts) (hs : s ∈ Icc 0 P.t₁) :
    ‖history P s y‖ ≤ sizeR w B := by
  have hn := lit.view.chart.large
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j,ne⟩ := exists_ne y.val
  exact (lit.view.bound P r₁.prefixes y j ne.symm s hs).root

end
end CoulombR3.Section3.TreeVolume

import CoulombR3.Section3.CoarseValid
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

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable (fld : Kick.Field B L) (h : Marked B P A o σ) (fix₁ : IndexFit o v z₂ p)
    (fine₁ : Fine w B U Z D k b n) (acc : Accurate w B A P) (cp : 1 ≤ C)
    (base : p x = 0)

variable (tree : q.tree.IsTree) (away : Away o x)
    (hr : (scene q i v t₀ F₀ S₀).L.anchor x ∈ Kick.span B)

def budget (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ) :=
  sizeR w B + 6 + B.L0 + 4*C

lemma budget_le (w : Coordinates.Range) (B : ExtendedBackground) (cp : 1 ≤ C) :
    sizeR w B+1+B.L0+C ≤ budget w B C ∧ 4+2*C ≤ budget w B C ∧ C ≤ budget w B C := by
  unfold budget
  have u : 1 ≤ sizeR w B := (boundsR _ _).1
  have v := B.hL0
  refine ⟨by linarith,by linarith,by linarith⟩

include r₁ in
lemma Realizes.anchor (x : H.verts) : (scene q i v t₀ F₀ S₀).L.anchor x ∈ Kick.span B :=
  ⟨(Kick.zero B).1.trans (le_max_right ..),(r₁.fits x).trans r₁.ends⟩

include r₁ lit rel fine₁ h fix₁ fld acc cp away base in
theorem Realizes.global_test :
    roughGlobal q.tree tree x L (running B tree x σ) (Kick.zero B)
      (fun _ => reset B tree x σ L p hr z₂.2) (good w B C tree x σ) (budget w B C) p := by
  let z₃ := reset B tree x σ L p hr z₂.2
  let Y₁ := legs B tree x σ L z₃ p
  have d₀ := r₁.playing lit rel fld tree away h fix₁ hr
  have u : 1 ≤ (n:ℝ) := by have t := lit.view.chart.large; exact_mod_cast (by omega : 1 ≤ n)
  have hs : 0 ∈ Icc 0 P.t₁ := ⟨le_rfl,r₁.physical_copy.nn⟩
  have b := (budget_le w B cp).1
  intro y
  have init : ‖Kick.path (Y₁ y) 0‖ ≤ sizeR w B + 1 := by
    have diff := (Played.close r₁ lit rel d₀ acc fine₁ y hs).trans (allowance_one u)
    rw [norm_sub_rev] at diff
    exact (norm_le_norm_sub_add _ (history P 0 y)).trans
      (by rw [add_comm]; exact add_le_add (r₁.bounded lit y hs) diff)
  refine ⟨r₁.guarded lit rel h fix₁ fine₁ base tree away y,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,←legs_zero]
    exact init.trans (by linarith only [cp,b,B.hL0])
  intro s hs
  exact (Kick.speed_bound (Y₁ y) d₀.field (d₀.signal y) (zero_le_one.trans cp)
    r₁.physical_copy hs).trans ((add_le_add_left
      (add_le_add_left ((norm_snd_le _).trans init) _) _).trans b)

end
end CoulombR3.Section3.TreeVolume

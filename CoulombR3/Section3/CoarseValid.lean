import CoulombR3.Section3.CoarsePlaying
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

def good (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q)) (y : H.verts) :=
  {a : RoughPin | a.1 ∈ Kick.span B ∧ ‖a.2.2‖ ≤ extent w B ∧
    ((∃ z, roughChild q.tree tree x (flags σ) z y) → a ∈ admitted n B.Tbar B.T C)}

lemma good_m (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q)) (y : H.verts) :
    MeasurableSet (good w B C tree x σ y) := by
  have a : MeasurableSet {z : RoughPin | z.1 ∈ Kick.span B} :=
    measurableSet_Icc.preimage measurable_fst
  have b : MeasurableSet {z : RoughPin | ‖z.2.2‖ ≤ extent w B} :=
    measurableSet_le measurable_snd.snd.norm measurable_const
  by_cases h : ∃ z, roughChild q.tree tree x (flags σ) z y
  · simp only [good,h,true_implies]
    exact a.inter (b.inter (admitted_m ..))
  simp only [good,h,false_implies,and_true]
  exact a.inter b

include r₁ lit rel fine₁ in
lemma Realizes.pin_vel (j : Ed q) : ‖(z₂.1 j).2‖ ≤ extent w B := by
  have t : ‖(truth o v P j).2‖ ≤ sizeR w B :=
    (r₁.range lit.view.bound o j _ (r₁.clock j).2).phase.2.2
  have nn := lit.view.chart.large
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have u : ‖(z₂.1 j).2 - (truth o v P j).2‖ ≤ 1 :=
    (norm_snd_le (z₂.1 j-truth o v P j)).trans
      ((r₁.crossing lit rel j).trans (fine₁.2.trans (allowance_one a)))
  unfold extent
  linarith [norm_le_norm_sub_add (z₂.1 j).2 (truth o v P j).2]

include r₁ lit rel fine₁ h fix₁ base in
lemma Realizes.guarded (tree : q.tree.IsTree) (away : Away o x) (y : H.verts) :
    p y ∈ good w B C tree x σ y := by
  by_cases r : y=x
  · subst y
    rw [base]
    refine ⟨Kick.zero B,?_,?_⟩
    · change ‖(0:R3)‖ ≤ _
      rw [norm_zero]
      exact (extent_pos ..).le
    rintro ⟨z,g,_⟩
    rw [dist_self] at g
    omega
  let j := incoming tree x ⟨y,r⟩
  have e := away.endpoints tree ⟨y,r⟩
  have yj : o.child j = y := e.1
  rw [show p y = _ from (congrArg p yj.symm).trans (fix₁ j)]
  refine ⟨(r₁.timing j).1,r₁.pin_vel lit rel fine₁ j,?_⟩
  rintro ⟨z,g,rfl,f⟩
  have m : j ∈ σ := by
    apply (flag_at o j).mp
    rw [yj,show o.father j = _ from e.2]
    exact f.symm
  have b := (r₁.prediction lit rel j ((h j).mp m)).valid
  rw [r₁.physical_copy.size] at b
  exact b

end
end CoulombR3.Section3.TreeVolume

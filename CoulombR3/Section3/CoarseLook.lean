import CoulombR3.Section3.CoarseUnique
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

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {F₁ : H.verts → ℝ → R3} {Y₁ : ∀ y, RoughLeg (Kick.span B) L.value (F₁ y)}
    (run₁ : Played B P A C x o v z₂ L F₁ Y₁ ((scene q i v t₀ F₀ S₀).L.anchor x))

lemma split_dist {a b c d : R3} {R : ℝ} (v : ‖a-c‖ ≤ R) (w : ‖b-d‖ ≤ R) :
    ‖a-b‖ ≤ ‖c-d‖+2*R ∧ ‖c-d‖ ≤ ‖a-b‖+2*R := by
  have x := dist_triangle a c b
  have y := dist_triangle c d b
  have z := dist_triangle c a d
  have u := dist_triangle a b d
  simp only [dist_eq_norm] at x y z u
  rw [norm_sub_rev d b] at y
  rw [norm_sub_rev c a] at z
  constructor <;> linarith

include lit rel r₁ acc fine₁ run₁ in
lemma Played.radii (a b : H.verts) (hs : s ∈ Icc 0 P.t₁) :
    P.r a b s ≤ ‖(Y₁ a).x s - (Y₁ b).x s‖+2*brush n ∧
    ‖(Y₁ a).x s - (Y₁ b).x s‖ ≤ P.r a b s+2*brush n := by
  have nn : 1 ≤ (n:ℝ) := by linarith [r₁.size]
  exact split_dist
    ((norm_fst_le _).trans ((Played.close r₁ lit rel run₁ acc fine₁ a hs).trans (brush_ge nn)))
    ((norm_fst_le _).trans ((Played.close r₁ lit rel run₁ acc fine₁ b hs).trans (brush_ge nn)))

include lit rel r₁ acc fine₁ run₁ cp in
lemma Played.meet (actual : Reaches w B A n) (ne : a₁ ≠ b₁) (u : Seen B A P a₁ b₁) :
    ∃ t ∈ Icc 0 P.t₁, ‖(Y₁ a₁).x t - (Y₁ b₁).x t‖ ≤ budget w B C*brush n := by
  obtain ⟨t,hs,d⟩ := actual P r₁.prefixes _ _ (fun h => ne (Subtype.ext h)) u
  have nn : 1 ≤ (n:ℝ) := by linarith [r₁.size]
  refine ⟨t,hs,(Played.radii r₁ lit rel fine₁ acc run₁ a₁ b₁ hs).2.trans ?_⟩
  have k := d.trans ((under nn).trans (brush_ge nn))
  have f : 3 ≤ budget w B C := by linarith [(budget_le w B cp).2.1]
  linarith only [k,mul_le_mul_of_nonneg_right f (brush_pos nn).le]

include lit rel r₁ acc fine₁ run₁ cp h fix₁ in
lemma Played.apart (away : Away o x) (tree : q.tree.IsTree) (a b : H.verts)
    (m : roughChild q.tree tree x (flags σ) a b) (hs : s ∈ Icc 0 P.t₁) :
    Kick.speed n (p b)*|s-(p b).1| ≤ budget w B C * ‖(Y₁ a).x s-(Y₁ b).x s‖ +
      budget w B C * brush n := by
  have nn : 1 ≤ (n:ℝ) := by linarith [r₁.size]
  obtain ⟨g,e,t⟩ := m
  obtain ⟨j,rfl,rfl⟩ := away.link tree g e
  have y := (r₁.prediction lit rel j (h.heavy t.symm)).sep s hs
  rw [r₁.physical_copy.size,P.r_symm (o.child j) (o.father j)] at y
  rw [fix₁]
  apply y.trans
  refine (mul_le_mul_of_nonneg_left
    (Played.radii r₁ lit rel fine₁ acc run₁ _ _ hs).1 (zero_le_one.trans cp)).trans ?_
  rw [mul_add,←mul_assoc C 2]
  obtain ⟨_,f,g⟩ := budget_le w B cp
  exact add_le_add (mul_le_mul_of_nonneg_right g (norm_nonneg _))
    (by nlinarith [mul_le_mul_of_nonneg_right f (brush_pos nn).le,brush_pos nn])

end
end CoulombR3.Section3.TreeVolume

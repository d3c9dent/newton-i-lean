import CoulombR3.Section3.CoarseIndex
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

def flags (σ : Finset (Ed q)) : SimpleGraph H.verts :=
  fromEdgeSet (Subtype.val '' (σ : Set (Ed q)))
def Marked (B : ExtendedBackground) (P : GroupSystem n) (A : ℝ)
    (o : Orientation q) (σ : Finset (Ed q)) :=
  ∀ j, j ∈ σ ↔ hard B A P (o.child j) (o.father j)

lemma getFlags (B : ExtendedBackground) (P : GroupSystem n) (A : ℝ)
    (o : Orientation q) : ∃ σ, Marked B P A o σ :=
  ⟨Finset.univ.filter (fun j => hard B A P (o.child j) (o.father j)),fun _ => by simp⟩

lemma flag_at (o : Orientation q) (j : Ed q) :
    (flags σ).Adj (o.child j) (o.father j) ↔ j ∈ σ := by
  rw [flags,fromEdgeSet_adj,←o.names]
  constructor
  · rintro ⟨⟨e,h,eq⟩,_⟩
    exact (Subtype.ext eq : e=j) ▸ h
  intro m
  exact ⟨⟨j,m,rfl⟩,fun h => o.ne j (congrArg Subtype.val h)⟩

lemma flags_le (σ : Finset (Ed q)) : flags σ ≤ q.tree := by
  intro i j h
  obtain ⟨⟨e,_,eq⟩,_⟩ := (fromEdgeSet_adj _).mp h
  exact (mem_edgeSet _).mp (eq ▸ e.property)

lemma hard_swap (B : ExtendedBackground) (P : GroupSystem n) (A : ℝ) (i j : Fin n) :
    hard B A P i j ↔ hard B A P j i := by
  rw [hard,bulkWeight_symm]; rfl

lemma Marked.test (m : Marked B P A o σ) (adj : q.tree.Adj y z) :
    (flags σ).Adj y z ↔ hard B A P y z := by
  let j : Ed q := ⟨s(y,z),adj⟩
  rcases Sym2.eq_iff.mp (show s(y,z) = s(o.child j,o.father j) from o.names j) with h|h
  · rw [h.1,h.2,flag_at,m]
  rw [h.1,h.2,adj_comm,flag_at,m,hard_swap]

lemma Marked.heavy (m : Marked B P A o σ) (a : (flags σ).Adj y z) :
    hard B A P y z := (m.test (flags_le σ a)).mp a

def Matches {V : Type} (F : SimpleGraph V) :=
  ∀ ⦃v x y⦄, F.Adj v x → F.Adj v y → x=y

include lit r₁ in
lemma Realizes.pattern (h : Marked B P A o σ) : Matches (flags σ) := by
  obtain ⟨_,hn,hc,_⟩ := r₁.pay
  intro v x y a b
  apply Subtype.ext
  exact unique_partner r₁.prefixes hn hc (lit.view.chart.restore H m).choose_spec.ap
    (fun g => a.ne (Subtype.ext g)) (fun g => b.ne (Subtype.ext g))
    (h.heavy a) (h.heavy b)

include lit r₁ in
lemma Realizes.absent (h : Marked B P A o σ) {y : H.verts}
    (z : ∀ v, ¬(flags σ).Adj y v) (j : Fin n) (ne : y.val ≠ j) :
    ¬hard B A P y j := by
  intro d
  obtain ⟨x,rfl,g⟩ := r₁.contains lit y ne d
  exact z _ ((h.test (r₁.span.1 g)).mpr d)

end
end CoulombR3.Section3.TreeVolume

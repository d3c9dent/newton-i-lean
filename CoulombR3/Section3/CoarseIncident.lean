import CoulombR3.Section3.CoarsePattern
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

def running (B : ExtendedBackground) (tree : q.tree.IsTree) (x : H.verts)
    (σ : Finset (Ed q)) :=
  roughIncident q.tree tree x (flags σ) (fun _ => force n B.T)
    (a:=-B.Tbar) (b:=B.T) (fun _ p => (force_int _ _ p).integrableOn)

def IndexFit (o : Orientation q) (v : Times q) (z₂ : Phases (Ed q) × PhasePoint)
    (p : H.verts → RoughPin) :=
  ∀ j, p (o.child j) = (v j,z₂.1 j)

lemma Away.child (a : Away o x) (tree : q.tree.IsTree) (j : Ed q) (m : j ∈ σ) :
    roughChild q.tree tree x (flags σ) (o.father j) (o.child j) :=
  ⟨down_pos tree (a.ne j),a.parent tree _ _,((flag_at o j).mpr m).symm⟩

include lit r₁ rel in
lemma Realizes.signals (tree : q.tree.IsTree) (away : Away o x)
    (h : Marked B P A o σ) (l : IndexFit o v z₂ p) (y : H.verts) :
    Signal B P A C y.val ((running B tree x σ p).force y) := by
  by_cases d : ∃ z, (flags σ).Adj y z
  · obtain ⟨z,f⟩ := d
    have b := flags_le σ f
    let j : Ed q := ⟨s(y,z),b⟩
    have u : j ∈ σ := by
      obtain ⟨⟨e,m,e₁⟩,_⟩ := (fromEdgeSet_adj _).mp f
      exact (Subtype.ext e₁ : e=j) ▸ m
    have pred := r₁.prediction lit rel j ((h j).mp u)
    have s := roughIncident_signs q.tree tree x (flags σ) (fun _ => force n B.T)
      (a:=-B.Tbar) (b:=B.T) (fun _ p => (force_int _ _ p).integrableOn)
      (fun e f => (r₁.pattern lit h) e f) p (away.child tree j u)
    rw [l] at s
    rcases Sym2.eq_iff.mp (show s(y,z) = s(o.child j,o.father j) from o.names j) with a|a
    · rw [a.1]
      exact .inr ⟨_,_,o.ne j,(h j).mp u,pred,s.2⟩
    rw [a.1]
    exact .inr ⟨_,_,(o.ne j).symm,(hard_swap ..).mp ((h j).mp u),pred.reverse,
      by rw [flip_force]; exact s.1⟩
  refine .inl ⟨?_,fun j ne => r₁.absent lit h (not_exists.mp d) j ne⟩
  have u : ¬ ∃ z, roughChild q.tree tree x (flags σ) y z := fun ⟨z,_,_,m⟩ => d ⟨z,m⟩
  have l : ¬ ∃ z, roughChild q.tree tree x (flags σ) z y := fun ⟨z,_,_,m⟩ => d ⟨z,m.symm⟩
  simp only [running,roughIncident,dite_eq_right u,ite_eq_right l]

end
end CoulombR3.Section3.TreeVolume

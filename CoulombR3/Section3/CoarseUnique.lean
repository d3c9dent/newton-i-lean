import CoulombR3.Section3.CoarseTwo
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

include r₁ h in
theorem Realizes.one (cap₁ : Low w B Z D A n) (tree : q.tree.IsTree)
    (test : TestedPath B P A d o tree v a₁ b₁) (x : H.verts)
    (sz : chordCycleLen q.tree s(a₁,b₁) ≤ 300) :
    roughOneHard q.tree tree x (flags σ) s(a₁,b₁) := by
  obtain ⟨_,hn,hc,_⟩ := r₁.pay
  let J := (treePath q.tree tree a₁ b₁).toSubgraph
  have s := path_size tree a₁ b₁ sz
  have hi := r₁.low_tree cap₁ hn hc J (Walk.toSubgraph_connected _)
    (tree.isAcyclic.subgraph _) (by rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; exact s)
  have u (l r : H.verts) (w : roughOnHard q.tree tree x (flags σ) s(a₁,b₁) l r) :
      s(l,r) ∈ Reduction.edges J ∧ (n:ℝ)^(7/10:ℝ) < tint B A H hn hc s(l,r) ∧
      q.tree.dist x l + 1 = q.tree.dist x r := by
    obtain ⟨⟨e,rfl,a⟩,f,g⟩ := w
    refine ⟨?_,?_,(treeParent_spec q.tree tree x _ e).2⟩
    · simpa [Reduction.edges,J] using path_edge tree (flags_le σ a) f g
    rw [tint_eq B A hn hc a.ne,←r₁.physical_copy.size]
    exact h.heavy a
  intro l r l' r' b b'
  obtain ⟨e,t,m⟩ := u l r b
  obtain ⟨e',t',m'⟩ := u l' r' b'
  have key := only_hard _ _ (by linarith [r₁.size]) w.hu s
    (path_tint tree test hn hc) hi e e' t t'
  rcases Sym2.eq_iff.mp key with g|g
  · exact g.2
  rw [g.1,g.2] at m; omega

end
end CoulombR3.Section3.TreeVolume

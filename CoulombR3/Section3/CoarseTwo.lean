import CoulombR3.Section3.CoarseTree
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

lemma only_hard {I : Type} (J : Finset I) (f : I → ℝ) {N δ : ℝ}
    (hn : 1 < N) (hd : δ < 1/10) (sz : J.card ≤ 302)
    (lo : ∀ e ∈ J, N^(-alpha0) ≤ f e) (hi : ∏ e ∈ J, f e ≤ N^(1+δ))
    {e b : I} (a : e ∈ J) (c : b ∈ J) (u : N^(7/10:ℝ) < f e) (l : N^(7/10:ℝ) < f b) :
    e = b := by
  by_contra ne
  have np := zero_lt_one.trans hn
  have d : b ∈ J.erase e := Finset.mem_erase.mpr ⟨Ne.symm ne,c⟩
  let S := (J.erase e).erase b
  have sub : S ⊆ J := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have k : (S.card:ℝ) ≤ 302 := by exact_mod_cast (Finset.card_le_card sub).trans sz
  have small : 1+δ < 7/10+(7/10+ -alpha0*(S.card:ℝ)) := by
    norm_num [alpha0,beta0,gamma0]; linarith
  have v := Real.rpow_lt_rpow_of_exponent_lt hn small
  rw [Real.rpow_add np (7/10:ℝ),Real.rpow_add np (7/10:ℝ),Real.rpow_mul_natCast np.le] at v
  have bnd : (N^(-alpha0))^S.card ≤ ∏ i ∈ S, f i := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i m => lo i (sub m))
  rw [← Finset.mul_prod_erase J _ a,← Finset.mul_prod_erase _ _ d] at hi
  exact v.not_ge ((mul_le_mul u.le (mul_le_mul l.le bnd (by positivity)
    (le_trans (by positivity) l.le)) (by positivity) (le_trans (by positivity) u.le)).trans hi)

lemma path_size (tree : q.tree.IsTree) (a₁ b₁ : H.verts)
    (sz : chordCycleLen q.tree s(a₁,b₁) ≤ 300) :
    (Reduction.edges (treePath q.tree tree a₁ b₁).toSubgraph).card ≤ 302 := by
  have h : Reduction.edges (treePath q.tree tree a₁ b₁).toSubgraph =
      (treePath q.tree tree a₁ b₁).edges.toFinset := by
    ext e
    simp [Reduction.edges]
  rw [h]
  apply (List.toFinset_card_le _).trans
  rw [Walk.length_edges,treePath_length]
  change q.tree.dist a₁ b₁+1 ≤ 300 at sz
  omega

lemma path_tint (tree : q.tree.IsTree) (a : TestedPath B P A d o tree v a₁ b₁)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    ∀ e ∈ Reduction.edges (treePath q.tree tree a₁ b₁).toSubgraph,
      (n:ℝ)^(-alpha0) ≤ tint B A H hn hc e := by
  intro e h
  have mem : e ∈ (treePath q.tree tree a₁ b₁).edges :=
    by simpa [Reduction.edges] using h
  let j : Ed q := ⟨e,(treePath q.tree tree a₁ b₁).edges_subset_edgeSet mem⟩
  rw [show e = _ from o.names j,tint_eq B A hn hc (fun t => o.ne j (congrArg Subtype.val t))]
  exact (a j mem).1

end
end CoulombR3.Section3.TreeVolume

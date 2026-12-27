import CoulombR3.Section3.CoarsePath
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

def Low (w : Coordinates.Range) (B : ExtendedBackground) (Z D A : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n} (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (H : Full n) {ε : ℝ},
    w.Prefixes B A P → w.Selected B A ε D Z H (labels hn hc) →
    ∀ J : Full n, J.Connected → J.coe.IsAcyclic → J.edgeSet.ncard ≤ 302 →
      ∏ e ∈ Reduction.edges J, Section3.total B A (labels hn hc) e ≤ (n:ℝ)^(1+w.δ')

theorem low (w : Coordinates.Range) (B : ExtendedBackground) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ A : ℝ, 0 < A →
    ∀ᶠ n : ℕ in atTop, Low w B Z D A n := by
  filter_upwards [small_tree29 w.hk w.hd (w.hd'.trans w.hu) w.hd' 302] with Z h
  intro D dp A ap
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h D dp)] with n small
  intro P hn hc H ε pref sel
  obtain ⟨a,X,rfl,_⟩ := sel
  have nn : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨pos,nn',eq⟩ := Section3.Exterior.physical_weights pref.first nn ap (labels hn hc)
  exact fun J con ac sz => small _ (show 0 < (n:ℝ)^w.ζ by positivity)
    _ (fun e => (pos e).le) _ nn' eq a J con ac sz

def tint (B : ExtendedBackground) (A : ℝ) (H : Full n) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) :=
  Section3.total B A (labels hn hc) ∘ embedEdge H

lemma tint_eq (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (e : y₁ ≠ y₂) :
    tint B A H hn hc s(y₁,y₂) = bulkWeight P B.T A y₁ y₂ :=
  price_eq hn hc B A (fun h => e (Subtype.ext h))

include r₁ in
lemma Realizes.low_tree (cap₁ : Low w B Z D A n)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (J : q.tree.Subgraph)
    (con : J.Connected) (ac : J.coe.IsAcyclic) (sz : J.edgeSet.ncard ≤ 302) :
    ∏ e ∈ Reduction.edges J, tint B A H hn hc e ≤ (n:ℝ)^(1+w.δ') := by
  let W := asSub r₁.span.2.1 J
  have edge : (W.map H.hom).edgeSet = embedEdge H '' W.edgeSet := Subgraph.edgeSet_map ..
  have ec : (W.map H.hom).edgeSet.ncard = W.edgeSet.ncard := by
    rw [edge,Set.ncard_image_of_injective _ (embed_inj H)]
  have vc : (W.map H.hom).verts.ncard = W.verts.ncard :=
    Set.ncard_image_of_injective _ (show Function.Injective H.hom from Subtype.val_injective)
  have c : W.Connected := ⟨con.coe⟩
  have tree : (W.map H.hom).coe.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨(c.map H.hom).coe,?_⟩
    have k := (isTree_iff_connected_and_card.mp (show W.coe.IsTree from ⟨c.coe,ac⟩)).2
    rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq] at k ⊢
    rwa [ec,vc]
  obtain ⟨_,_,_,_,u,_,_⟩ := r₁
  have b := cap₁ hn hc H u.phys u.chosen _ (c.map H.hom) tree.isAcyclic
    (ec.trans_le (show W.edgeSet.ncard ≤ 302 from sz))
  have eq : Reduction.edges (W.map H.hom) = (Reduction.edges W).image (embedEdge H) := by
    ext e; simp [Reduction.edges,edge]
  rw [eq,Finset.prod_image (embed_inj H).injOn] at b
  exact b

end
end CoulombR3.Section3.TreeVolume

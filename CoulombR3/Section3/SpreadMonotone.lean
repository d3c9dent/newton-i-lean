import CoulombR3.Section3.SpreadExcise
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

lemma cycle_rank {S : Finset (Sym2 V)} (cy : loopSet G S) : 1 ≤ graphNullity G := by
  have m := loop_card cy
  obtain ⟨e,p⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have := drop_rank (cyclic_iff.mpr ⟨S,cy,p⟩)
  omega

lemma rank_formula {J : G.Subgraph} (c : J.Connected) : graphNullity J.coe = Reduction.d J := by
  rw [graphNullity,card_connectedComponent_eq_one_iff.mpr c.coe,coe_edgeSet_ncard,Nat.card_coe_set_eq]
  rfl

lemma rank_map (J : H.coe.Subgraph) (c : J.Connected) :
    graphNullity J.coe = graphNullity (J.map H.hom).coe := by
  rw [rank_formula c,rank_formula (c.map _)]
  unfold Reduction.d
  have v : (J.map H.hom).verts.ncard = J.verts.ncard :=
    Set.ncard_image_of_injective _ H.hom_injective
  rw [v,Subgraph.edgeSet_map,Set.ncard_image_of_injective _ (Sym2.map.injective H.hom_injective)]

lemma rising {I J : G.Subgraph} {k g : ℕ} (c : I.Connected)
    (s : Relation.ReflTransGen (Reduction.Move N η A b₀ w g k) I J) :
    J.Connected ∧ I ≤ J ∧ Reduction.d I ≤ Reduction.d J := by
  induction s with
  | refl => exact ⟨c,le_rfl,le_rfl⟩
  | tail _ a ih =>
    rcases a with ⟨_,m,_,e,_,_,rfl⟩|u
    · have h := touch_conn29 _ ih.1 m e
      exact ⟨h,ih.2.1.trans le_sup_left,d_mono h c (ih.2.1.trans le_sup_left)⟩
    exact ⟨u.2.1,ih.2.1.trans u.1,ih.2.2.trans u.2.2.1.le⟩

lemma only_grow {I J : G.Subgraph} {k g : ℕ} (p : 1 ≤ N) (hp : 0 ≤ η)
    (c : I.Connected) (rk : 1 ≤ Reduction.d I)
    (lo : ∀ e ∈ I.edgeSet, 1 ≤ w e)
    (s : Relation.ReflTransGen (Reduction.Move N η A b₀ w g k) I J)
    (one : Reduction.d J ≤ 1) : ∀ e ∈ J.edgeSet, 1 ≤ w e := by
  induction s with
  | refl => exact lo
  | tail s a ih =>
    obtain ⟨c₀,_,b⟩ := rising c s
    rcases a with ⟨u,m,v,e,_,he,rfl⟩|h
    · have j := d_mono (touch_conn29 _ c₀ m e) c₀ le_sup_left
      rw [touch_edges29]
      intro i hi
      rcases hi with rfl|hi
      · exact (Real.one_le_rpow p hp).trans he.le
      exact ih (j.trans one) i hi
    have := h.2.2.1
    omega

end
end CoulombR3.Section3.Spread

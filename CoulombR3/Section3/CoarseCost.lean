import CoulombR3.Section3.CoarseEvidence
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

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

variable (panel : Panel w B U M ε d Z D A C k b n data)
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin} {z₂ : Phases (Ed q) × PhasePoint}
  {E₁ : Set (Config (Ed q))}

def unit39 (w : Coordinates.Range) (B : ExtendedBackground) (A C : ℝ) :=
  (8:ℝ≥0∞) * max 1 (volume39 w B C) * roughEdgeCost (ceiling w B A)

lemma bill_finite (w : Coordinates.Range) (B : ExtendedBackground) (A C : ℝ) :
    unit39 w B A C ≠ ⊤ := by
  have v := volume39_lt w B C
  have f := roughEdgeCost_finite (ceiling w B A)
  unfold unit39; finiteness

lemma cheap (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) :
    1 ≤ roughEdgeCost (ceiling w B A) := by
  have z : 1 ≤ ENNReal.ofReal (ceiling w B A) := ENNReal.one_le_ofReal.mpr (le_max_left ..)
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ z)

def charge39 (w : Coordinates.Range) (n card r tax : ℕ) (U : ℝ≥0∞) :=
  U ^ card * ENNReal.ofReal ((n:ℝ)^(13*w.p.nu*tax-roughD0*r))

lemma cost_final (w : Coordinates.Range) (B : ExtendedBackground) (A C : ℝ)
    (q : Branch H) (tax r L : ℕ) (hn : 0 < (n:ℝ))
    (active : 0 < H.edgeSet.ncard) (sz : q.tree.edgeFinset.card ≤ H.edgeSet.ncard)
    (count : L ≤ 8^H.edgeSet.ncard) :
    ENNReal.ofReal ((n:ℝ)^(13*w.p.nu*tax)) *
      (L*(max 1 (volume39 w B C) * cost39 w B A q r)) ≤
      charge39 w n H.edgeSet.ncard r tax (unit39 w B A C) := by
  have v : (L:ℝ≥0∞) ≤ 8 ^ H.edgeSet.ncard := by exact_mod_cast count
  let M := max 1 (volume39 w B C)
  have m : M ≤ M ^ H.edgeSet.ncard := le_self_pow₀ (le_max_left ..) (by omega)
  have t := pow_le_pow_right₀ (cheap w B A) sz
  unfold charge39 unit39 cost39
  rw [sub_eq_add_neg,←neg_mul, Real.rpow_add hn,ENNReal.ofReal_mul (by positivity),
    mul_pow,mul_pow]
  calc
    _ ≤ ENNReal.ofReal ((n:ℝ)^(13*w.p.nu*tax)) *
      (8^H.edgeSet.ncard * (M^H.edgeSet.ncard *
        (roughEdgeCost (ceiling w B A) ^ H.edgeSet.ncard *
        ENNReal.ofReal ((n:ℝ) ^ (-roughD0 * r))))) :=
      mul_le_mul' le_rfl (mul_le_mul' v (mul_le_mul' m (mul_le_mul' t le_rfl)))
    _ = _ := by unfold M; ring

lemma tr_count (sub : q.tree ≤ H.coe) :
    q.tree.edgeFinset.card ≤ H.edgeSet.ncard ∧ Fintype.card (Ed q) ≤ H.edgeSet.ncard := by
  have h : q.tree.edgeSet.ncard ≤ H.edgeSet.ncard :=
    (Set.ncard_le_ncard (edgeSet_mono sub)).trans_eq (coe_edgeSet_ncard H)
  refine ⟨?_,?_⟩
  · rw [← Set.ncard_coe_finset,coe_edgeFinset]
    exact h
  · rwa [←Nat.card_eq_fintype_card,Ed,Nat.card_coe_set_eq]

lemma choices (q : Branch H) (tree : q.tree.IsTree) (sub : q.tree ≤ H.coe) :
    Fintype.card (Finset (Ed q) × (H.verts × H.verts)) ≤ 8^H.edgeSet.ncard ∧
    Fintype.card (Finset (Ed q) × ↥(Coordinates.edges H.coe).powerset) ≤
      8^H.edgeSet.ncard := by
  have u : Fintype.card H.verts ≤ H.edgeSet.ncard + 1 := by
    have c := (isTree_iff_connected_and_card.mp tree).2
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at c
    rw [← c]
    exact Nat.add_le_add_right (tr_count sub).2 _
  have h : Fintype.card H.verts ≤ 2^H.edgeSet.ncard := u.trans (Nat.lt_two_pow_self)
  have m := Nat.pow_le_pow_right (by decide : 0<2) (tr_count sub).2
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_coe,Finset.card_powerset,edge_count,
    show 8=2*(2*2) by decide,mul_pow,mul_pow]
  exact ⟨Nat.mul_le_mul m (Nat.mul_le_mul h h),Nat.mul_le_mul m
    (Nat.le_mul_of_pos_right _ (by positivity))⟩

end
end CoulombR3.Section3.TreeVolume

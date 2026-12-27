import NewtonI.Single.Price

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

variable {data : RoughFieldData B.Tbar B.T}
  {c : Certified B data n} {j : Desk q x}
  {E : Set (H.verts → RoughPin)} {f : {v // ¬free v} → RoughPin}
  {v₁ v₂ v₃ : H.verts} {K : ℝ≥0∞}

def toll (B : Kit) (q : Branch H) :=
  quota n * roughEdgeCost B.M ^ q.tree.edgeFinset.card

def charge (μ : H.verts → Measure RoughPin)
    {free : H.verts → Prop} [DecidablePred free]
    (f : {v // ¬free v} → RoughPin) (E : Set (H.verts → RoughPin)) :=
  Measure.pi (fun v : Subtype free => μ v) (roughPinSection free f E)

lemma residue (tree : q.tree.IsTree) (law : ProductLaw B x μ) (i : Subtype free) :
    ∏ y ∈ Finset.univ.erase i, μ y.val univ ≤ roughEdgeCost B.M ^ q.tree.edgeFinset.card := by
  have m := ENNReal.one_le_ofReal.mpr B.mass
  have u : ENNReal.ofReal B.M ≤ roughEdgeCost B.M := by
    have a := pow_le_pow_right₀ m (by decide : 1 ≤ 4)
    rw [pow_one] at a
    have b := a.trans (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 4))
    have e := pow_le_pow_right₀ (m.trans b) (by decide : 1 ≤ 2)
    rw [pow_one] at e
    exact b.trans e
  have sz : (Finset.univ.erase i).card ≤ q.tree.edgeFinset.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have e : Fintype.card (Subtype free) ≤ Fintype.card H.verts :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have g := tree.card_edgeFinset
    omega
  have k := Finset.prod_le_prod (s:=Finset.univ.erase i) (fun v _ => (law.mass v.val).trans u)
  rw [Finset.prod_const] at k
  exact k.trans (pow_le_pow_right₀ (cheap B) sz)

lemma charge_one (tree : q.tree.IsTree) (law : ProductLaw B x μ)
    (i : Subtype free) (me : MeasurableSet E)
    (u : ∀ p, μ i {r | update p i.val r ∈ E} ≤ quota n) :
    charge μ f E ≤ toll B q := by
  let := law.finite
  exact (rough_path_charge μ free f i me u).trans (mul_le_mul' le_rfl (residue tree law i))

lemma charge_sub {F : Set (H.verts → RoughPin)} (e : E ⊆ F) : charge μ f E ≤ charge μ f F :=
  measure_mono (preimage_mono e)

lemma charge_union {F : Set (H.verts → RoughPin)} :
    charge μ f (E ∪ F) ≤ charge μ f E + charge μ f F := by
  unfold charge roughPinSection
  rw [preimage_union];exact measure_union_le _ _

lemma total_toll (c : Certified B data n) :
    16 * toll B q ≤ cost B q 1 := by
  rw [toll,←mul_assoc,mul_comm]
  exact mul_le_mul' le_rfl (quota_pay c.fit.1.toLarge)

end
end NewtonI.Coarse.Single


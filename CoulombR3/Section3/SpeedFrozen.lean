import CoulombR3.Section3.SpeedAgain
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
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
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Specification.Diagram
variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
    {v₀ : Ed q → RoughPin} {σ : Finset (Ed q)} {turn : Orientation q}
    {tree₀ : q.tree.IsTree} {f₁ : PinsIn q J → ℝ} {P₁ : Config (Core q J)}
    {μ : H.verts → Measure RoughPin}

def ordinary (sub : (twig q J).IsTree) (x : J.verts) (G₁ : SimpleGraph J.verts)
    (y w : J.verts) :=
  ∃ h : 0 < (twig q J).dist x y, treeParent (twig q J) sub x y h = w ∧ ¬G₁.Adj w y

lemma drive_update (e : ordinary sub root G₁ i₀ i₁) (pin₁ : RoughPin) :
    drive B sub root G₁ (update p₃ i₀ pin₁) = drive B sub root G₁ p₃ := by
  apply (roughIncident_inputs (twig q J) sub root G₁ (fun _ => force n B.T)
    (a:=-B.Tbar) (b:=B.T) (fun _ p => (force_int _ _ p).integrableOn)
    (fun _ => force_m _ _)).1
  intro y h adj
  refine update_of_ne ?_ _ _
  rintro rfl
  obtain ⟨_,rfl,no⟩ := e
  exact no adj

lemma freeze (j : Diagram q J root) (e : ordinary j.tree root j.marks i₀ i₁)
    (pin₁ : RoughPin) (y : J.verts) (t : ℝ) :
    j.path B L (update p₃ i₀ pin₁,z) y t =
      (roughArrayForest (twig q J) j.tree root (drive B j.tree root j.marks p₃) (Kick.zero B) ∅
        (update p₃ i₀ pin₁)).vertexAt L (Kick.zero B)
        ((drive B j.tree root j.marks p₃).integrable y) (fun _ => z) y t := by
  exact congrArg (fun g : RoughVertexForces J.verts (-B.Tbar) B.T =>
    (roughArrayForest (twig q J) j.tree root g (Kick.zero B) ∅
      (update p₃ i₀ pin₁)).vertexAt L (Kick.zero B)
      (g.integrable y) (fun _ => z) y t) (drive_update e pin₁)

def hitUnit (W : ℝ) := 8 * (257 * unitBallVolumeR3) * ((2+2*W)/(14/15))^2
def hitFee (W N : ℝ) := ENNReal.ofReal (hitUnit W * (step N / lag N))

lemma once_more (j : Diagram q J root) (e : ordinary j.tree root j.marks i₀ i₁)
    (data : RoughFieldData B.Tbar B.T) (cp : 1 ≤ C) (pn : 0 < (n:ℝ)) (st : step n ≤ lag n)
    {mu₁ : Measure RoughPin}
    (ctl : TreeVolume.Control B.Tbar B.T (extent r B) (ceiling r B A) (fee r B A n) mu₁)
    (base : J.verts → RoughPin) (z : PhasePoint) :
    mu₁ {p | (update base i₀ p,z) ∈ again r B C data.field j i₀ i₁} ≤
      ENNReal.ofReal (fee r B A n) * ENNReal.ofReal (B.T - -B.Tbar) * hitFee (budget r B C) n := by
  obtain ⟨m,h,dom⟩ := ctl.dom
  have wp := zero_le_one.trans (cp.trans (budget_le r B cp).2.2)
  obtain ⟨hv,par,_⟩ := id e
  have k := rough_child_not_ancestor_of_parent (twig q J) j.tree root i₀ hv
  rw [par] at k
  rw [sub_neg_eq_add]
  refine rough_terminal_extended_pin_bound (twig q J) j.tree root data.short
    (drive B j.tree root j.marks base) (Kick.zero B) (fun _ => z) base hv k (extent_pos _ _)
    (mul_pos (by norm_num) (allowance_pos pn)) st wp mu₁ m dom ?_ ?_ ?_
  · apply MeasurableSet.preimage (again_m j)
    apply Measurable.prodMk _ measurable_const
    apply Measurable.of_eval
    intro v
    by_cases t : v = i₀
    · simp [t]; exact measurable_id
    simp only [update_of_ne t]; exact measurable_const
  · intro p hp t ht
    have g (v : J.verts) : ‖(j.path B data.field (update base i₀ p,z) v t).2‖ ≤ budget r B C :=
      (hp.1 v).2.2 t ht
    simp_rw [freeze j e] at g
    exact ⟨g _,g _⟩
  · intro p hp
    obtain ⟨t,ht,d,u⟩ := hp.2
    simp only [update_self] at d
    change ‖(j.path B data.field (update base i₀ p,z) i₀ t).1 -
      (j.path B data.field (update base i₀ p,z) i₁ t).1‖ ≤ step n at u
    rw [freeze j e,freeze j e] at u
    exact ⟨t,ht,d,u⟩

end
end CoulombR3.Section3.VelocityTest

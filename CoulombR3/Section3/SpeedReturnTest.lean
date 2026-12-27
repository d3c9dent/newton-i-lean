import CoulombR3.Section3.SpeedRehearse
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

variable {ξ : J.verts} {cut : Option (Sym2 J.verts)} {F₀ : Set (Sym2 (Fin n))}
    {use : Set (Ed q)} {x₀ : H.verts} {m₀ : Mode H}
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)

variable (held : Held tree₀ J) (away : Away turn root.val) {j₁ : Ed q}

include tree₀ away in
lemma ordinary_incoming (σ : Finset (Ed q)) (no : j₁ ∉ σ)
    (ci : i₀.val = turn.child j₁) (fi : i₁.val = turn.father j₁) :
    ordinary sub root (shrink J σ) i₀ i₁ := by
  have hv : 0 < q.tree.dist root.val i₀.val := by rw [ci]; exact down_pos tree₀ (away.ne j₁)
  have h : 0 < (twig q J).dist root i₀ := by rwa [twig_dist tree₀ sub]
  refine ⟨h,Subtype.ext ((twig_parent tree₀ sub root i₀ h hv).trans ?_),fun a => no ?_⟩
  · revert hv
    rw [ci,fi]
    exact away.parent tree₀ j₁
  apply (flag_at turn j₁).mp
  rw [←ci,←fi]
  exact a.symm

include held away panel
lemma returns_capture
    (ev : Evidence r B U bM ε d Z D₀ A k b (.specified J ξ cut) turn root.val F₀ use v₀ z₀ s)
    (at₀ : f₁ (inner J v₀) = s)
    (ci : i₀.val = turn.child j₁) (fi : i₁.val = turn.father j₁)
    (free : ¬ hard B A ev.system (turn.child j₁) (turn.father j₁))
    (ht : t ∈ Icc (-B.Tbar) ev.system.t₁)
    (far : lag n ≤ |t - (v₀ j₁).1|)
    (close : ‖(actual ev.system i₀.val t).1 - (actual ev.system i₁.val t).1‖ ≤
      2 * TreeVolume.allowance n) :
    (inner J v₀,z₀) ∈ returns held away sub r B C data.field f₁ := by
  obtain ⟨σ,hσ⟩ := ev.mark
  have c := closed_of_evidence panel ev hσ
  obtain ⟨m,g⟩ := on_board (tree₀:=tree₀) panel away ev hσ
  have u := replant_at held away v₀
  have o := ordinary_incoming (tree₀:=tree₀) (sub:=sub) away σ (fun a => free ((hσ j₁).mp a)) ci fi
  refine ⟨⟨(shrink J σ,i₀,i₁),o⟩,?_⟩
  let j := direct sub root (shrink J σ) i₀ i₁
  let p := replant held away (inner J v₀)
  let z := image39 B data.field (emptyRow tree₀ root.val σ) (plant tree₀ away v₀) s z₀
  change (p,redirect B data.field (direct sub root (shrink J σ) i₀ i₁) p (f₁ (inner J v₀)) z₀)
    ∈ again _ _ _ _ j i₀ i₁
  rw [at₀,redirect_now (tree:=tree₀) c m u]
  change (p,z) ∈ again r B C data.field j i₀ i₁
  refine ⟨up_global (tree:=tree₀) (i₀:=i₀) (i₁:=i₁) c m u g,t,⟨ht.1,ht.2.trans ev.earlier.ends⟩,?_,?_⟩
  · change lag n ≤ |t - (replant held away (inner J v₀) i₀).1|
    rwa [u i₀,ci,plant_at]
  have acc (y : J.verts) :
      ‖(actual ev.system y.val t).1 - (j.path B data.field (p,z) y t).1‖ ≤ TreeVolume.allowance n := by
    change ‖_ - (roughOrbit _ sub root data.field (drive B sub root (shrink J σ))
      (Kick.zero B) (fun _ => z) p y t).1‖ ≤ _
    rw [twig_orbit (tree:=tree₀) c m u]
    exact rehearsal (tree₀:=tree₀) panel away ev hσ ht y.val
  unfold Diagram.gap
  refine (norm_sub_le_norm_sub_add_norm_sub _ (actual ev.system i₀.val t).1 _).trans ?_
  rw [norm_sub_rev _ (actual ev.system i₀.val t).1]
  refine (add_le_add (acc i₀) ((norm_sub_le_norm_sub_add_norm_sub _ (actual ev.system i₁.val t).1 _).trans
    (add_le_add close (acc i₁)))).trans ?_
  unfold step; linarith

end
end CoulombR3.Section3.VelocityTest

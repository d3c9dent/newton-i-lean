import CoulombR3.Section3.CoordinatesDomain
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

open Replay CoulombR3.Section3.Coordinates.Tree Reduction.Blocks
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}

variable {b₀ : ℝ} {I : Full n} {J : H.coe.Subgraph} {η : ℝ}

variable {c : Order H} {X : List (Sym2 H.verts)}

variable {m : Mode H} {q : Branch H}
  {Y : Set (Sym2 H.verts)} {U₀ : Set (Sym2 (Fin n))}

theorem sample (r : Request w B A ε D Z b₀ k i hn hc m)
    (build : Compiler w B A ε D Z b₀ k n)
    (y : State n) (x : Phases H.verts) (p : history P 0 = fill y x)
    (r₀ : H.verts → ℝ) (t : Pins.Times n) (v : Pins.Request n) (hi : v.slot = i)
    (sync : v.sync = (build r).val.order.paths)
    (a : Pins.Valid B U w.base A (labels hn hc) H w.g k b w.ν v)
    (ht : t ∈ Pins.eligible B U w.base A d M (labels hn hc) H
      (by exact_mod_cast hn : 3 ≤ (n:ℝ)) Z w.g k b w.ν v)
    (anchor : ∀ j, (build r).val.order.z j = j → r₀ j ∈ Icc 0 P.t₁)
    (ask : Chosen B (w.q i) H (build r).val.order.π hn hc) :
    let c := (build r).val.order
    let F := H.edgeSet ∩ (Pins.actualF (labels hn hc) w.ν : Set (Sym2 (Fin n)))
    let Y := {e | e ∈ c.forest.edgeSet ∧ e ∉ c.R.edgeSet ∧ matched B U (w.q i) (edge H hn hc e)}
    x ∈ w.fibre B U M ε d Z D A b₀ k b i c t r₀ F Y y := by
  have h := unrestrict a ht
  rw [hi,sync] at h
  exact ⟨P,hn,hc,m,r,build,p,rfl,
    ⟨fun _ u => ⟨fun m => ⟨u,m⟩,And.right⟩,
      fun _ u v => ⟨fun m => ⟨u,v,m⟩,fun m => m.2.2⟩,h,ht.2.2,anchor,ask⟩⟩

end Range

/-- Manuscript proposition (coordinates). Every reduction, including with a
specified seed, is constructed before times are chosen. In each fibre both
the prefix endpoint and the witnesses may vary with the initial phases. -/
theorem proposition_3_6_coordinates (w : Range) (B : ExtendedBackground) :
    ∃ U M, w.Clocks B U M ∧ ∃ b₀ k, w.Tests b₀ k ∧
    ∀ᶠ d : ℝ in 𝓝[>] 0, Pins.Slots w.g w.ν d ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, w.Tiny ε ∧
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ b : ℕ,
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
    Nonempty (w.Compiler B A ε D Z b₀ k n) ∧
    ∀ (H : Full n) (i : ℕ) (c : Range.Order H) (t : Pins.Times n) (r₀ : H.verts → ℝ)
      (F : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (y : State n),
      let D' := w.fibre B U M ε d Z D A b₀ k b i c t r₀ F Y y
      let f := (c.scene i t r₀ F Y).L.measure y
      InjOn f D' ∧ ∀ x ∈ D', ContDiffAt ℝ ∞ f x ∧ 1/2 ≤ |(fderiv ℝ f x).det| := by
  obtain ⟨U,M,h⟩ := w.clocks B
  obtain ⟨b₀,k,t⟩ := w.tests
  refine ⟨U,M,h,b₀,k,t,?_⟩
  have v : 0 < w.ν (w.g+1)/100000 := div_pos (levels_pos w.ha w.p.hnu_pos _ _) (by norm_num)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds v)] with d dp ds
  have s : Pins.Slots w.g w.ν d := slots w.ha w.p.hnu_pos dp ds
  refine ⟨s,?_⟩
  filter_upwards [w.small] with ε e
  exact ⟨e,Range.assertion e t h s⟩

end
end CoulombR3.Section3.Coordinates

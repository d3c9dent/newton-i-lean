import CoulombR3.Section3.SeedRough
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

variable {tree : q.tree.IsTree} {inside : x₀ ∈ J.verts}
    {C : ℝ} {L₀ : RoughSpatialField} {σ : Finset (Ed q)} {a₀ a₁ y₀ : H.verts}
    {data : RoughFieldData B.Tbar B.T}

variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
open Kick

variable {x : J.verts}

variable {ν : Ed q → Measure RoughPin} {ν₁ : H.verts → Measure RoughPin}
variable (held : Held tree J) (away : Away o root.val)

variable {f₁ : PinsIn q J → ℝ} {P₁ : Config (Core q J)}

structure Equipped (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM ε d Z D₀ A b₀ η θ C : ℝ) (k b n : ℕ) (K : ℝ≥0∞)
    (data : RoughFieldData B.Tbar B.T) : Prop where
  ready : Ready r B U bM ε d Z D₀ A b₀ η θ k b n K
  panel : Panel r B U bM ε d Z D₀ A C k (b+1) n data
  law : Solo r B A C data.field n

theorem equip {a₁ T₁ : ℝ} (S : Background.Solution a₁ T₁) (cl : r.Clocks S.extended U bM)
    (e : r.Tiny ε) (s : Pins.Slots r.g r.ν d) (g : r.γ < Restoration.top r)
    (ts : r.Tests b₀ k) (gp : Gaps r) (et : 0 < η) (ep : η < 1/100) (bp : 0 < b₀)
    (small : r.α < 1/10^7*((r.g:ℝ)+1)^(-4:ℤ)) (room : Room r ε θ) :
    ∀ᶠ Z : ℝ in atTop, ∃ D' : ℝ, 0 < D' ∧ selectionCut29 ε ≤ D' ∧ ∀ D₀ : ℝ, 0 < D₀ → D₀ < D' →
      ∀ b : ℕ, ∀ᶠ A : ℝ in 𝓝[>] 0, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ᶠ C : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
        Equipped r S.extended U bM ε d Z D₀ A b₀ η θ C k b n K S.toRoughFieldData := by
  filter_upwards [install S cl e s g ts gp et ep bp small room,install39 (data:=S.toRoughFieldData)
    cl (curvature S) e s g (field_model S)] with Z h j
  obtain ⟨D,m,floor,v⟩ := h
  refine ⟨min D 1,lt_min m one_pos,le_min floor (selectionCut29_one ε),?_⟩
  intro D₀ dp du b
  filter_upwards [v D₀ dp (lt_min_iff.mp du).1 b,j D₀ dp (lt_min_iff.mp du).2.le k (b+1)]
    with A l t
  obtain ⟨K,fk,p⟩ := l
  refine ⟨K,fk,?_⟩
  filter_upwards [eventually_ge_atTop 1,t] with C ge run
  filter_upwards [run,p,solo_law r S.extended A ge S.toRoughFieldData] with n c y z
  exact ⟨y,c,z⟩

namespace Seat
variable (p₁ : Seat a)
lemma test_mem (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l : p₁.Lives B U bM d Z A k b hn hc t)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    {z : Phases (Ed a.q) × PhasePoint} (rel : p₁.RelationAt P (project a.q t) z)
    {u v : a.J.verts} (ok : One B A d P a.turn (project a.q t) a.tree u.val v.val) :
    focus a.J (TreeVolume.pack (project a.q t) z) ∈ p₁.region B C data.field := by
  let e₀ := (TreeVolume.pack (project a.q t) z).1
  let ev : Evidence r B U bM ε d Z D₀ A k b a.mode a.turn a.origin a.F p₁.use e₀ z.2
      (anchorAt a.q a.origin a.i p₁.u a.F a.S e₀) :=
    ⟨P,a.i,b₀,p₁.u (project a.q t),a.S,l.realizes vc,rel,rfl⟩
  exact p₁.region_mem panel ev (u:=u) (v:=v) ok
end Seat

end
end CoulombR3.Section3.Specification

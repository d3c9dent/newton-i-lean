import CoulombR3.Section3.SeedTransfer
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

namespace Seat
lemma ordinary (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (ht : t ∈ a.useTimes B U A d bM Z k b hn hc a.free) (le : b ≤ b₃)
    (r₁ : p₁.Roots P (project a.q t)) (fit : p₁.Fitting (project a.q t)) :
    p₁.Lives B U bM d Z A k b₃ hn hc t := by
  refine ⟨unrestrict (vc.free_ok b).2.2 ht,?_,fun j _ => check_original vc.2.1 ht j,r₁,fit⟩
  intro m u a₁ a₂
  refine (ht.2.2 m u a₁ a₂).trans (mul_le_mul_of_nonneg_right ?_ B.hT.le)
  unfold Coordinates.Range.variation Pins.variationCap Pins.shifts
  push_cast
  gcongr

lemma original (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (ht : t ∈ a.useTimes B U A d bM Z k b hn hc a.free) (le : b ≤ b₃) :
    (zero a).Lives B U bM d Z A k b₃ hn hc t :=
  ordinary vc ht le (fun _ _ => ⟨le_rfl,(physical vc.1.phys.first).nn⟩)
    (fun _ h => (Set.notMem_empty _ h).elim)

lemma Lives.realizes (l : p₁.Lives B U bM d Z A k b hn hc t)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc) :
    Realizes r B U bM ε d Z D₀ A b₀ k b a.i a.q a.mode (project a.q t)
      (p₁.u (project a.q t)) a.F a.S P :=
  ⟨_,rfl,hn,hc,vc.1,vc.2.1,vc.2.2.1,vc.2.2.2.1,l.1,l.2.1,l.2.2.2.1,vc.2.2.2.2.chosen vc.2.1⟩

def checks (a : Route r H) (B : ExtendedBackground) (A d : ℝ) (P : GroupSystem n)
    (v : TreeVolume.Times a.q) :=
  Lit B A P a.J ∧ ExteriorCheck a.J B A d P a.q v

theorem reveal (ap : 0 < A) (vis : 4*r.α ≤ alpha0)
    (sub : R' ⊆ forget a.q '' p₁.space O U bM d ε b₀ η k b) :
    Admits r B U bM ε d Z D₀ A b₀ k b a.i a.q a.mode a.turn p₁.use p₁.u a.F a.S O.τ
      R' (checks a B A d) := by
  intro y v m
  obtain ⟨_,⟨⟨z,t⟩,⟨h,l⟩,rfl⟩,eq⟩ := sub m
  change (z.val,project a.q t) = (y,v) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have f := h.compatible ap (O.good z)
  exact ⟨_,O.start z,O.stop z,l.realizes f,l.2.2.2.2,light ap vis (J:=a.J) (ξ:=a.ξ)
    (cut:=a.cut) f.1,l.2.2.1⟩
end Seat

end
end CoulombR3.Section3.Specification

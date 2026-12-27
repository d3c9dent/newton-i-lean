import CoulombR3.Section3.SeedReceipt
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

variable {tree : q.tree.IsTree} {root : x₀ ∈ J.verts}
    {a : Ed q → RoughPin} {z : PhasePoint} {ρ : Ed q → Measure RoughPin}

variable {G₀ : Config (Core q J) → ℝ≥0∞} {K₀ : ℝ≥0∞}

theorem weighted_fee (h : FirstEquality.Stable r B U A n)
    (co : Charges r B U bM ε d Z D₀ A k b n K)
    (tree : q.tree.IsTree) (held : Held tree J) (span : q.tree ≤ H.coe)
    (away : Away o x₀) (root : x₀ ∈ J.verts) (paid : Kept q F₀) (onJ : LocalUse J use)
    (c : 13*r.p.nu*r.g ≤ roughD0/2)
    (lk : LocalLock q.order J) (snd : q.order.Sound r)
    (sub : q.order.forest ≤ q.tree) (fixed : q.order.z x₀ = x₀) (lt : TimeLocal J u x₀)
    (sur : Survey r B U bM ε d Z D₀ A k b n)
    (m : Measurable τ) (lu : Measurable u) (mr : MeasurableSet R)
    (mg : Measurable G₀)
    (live : Admits r B U bM ε d Z D₀ A b₀ k b i q (.specified J ξ cut) o use u F₀ S₀ τ R ask)
    (test : ∀ P v, ask P v → Lit B A P J ∧ ExteriorCheck J B A d P q v) :
    ∃ f, Measurable f ∧ Covers (B:=B) (U:=U) (bM:=bM) (ε:=ε) (d:=d) (Z:=Z) (D₀:=D₀) (A:=A) (b₀:=b₀)
        (k:=k) (b:=b) r (.specified J ξ cut) o x₀ use u i F₀ S₀ (G₀ ∘ focus J) f ∧
      payment B A τ o R f ≤ factor r B Z A k b q (.specified J ξ cut) *
      (exteriorRate r B A K H (delta q J F₀) * localCost r B U A q J ξ cut F₀ use G₀) := by
  let ρ := laws r B U A q (.specified J ξ cut) F₀ use
  have : ∀ e, IsFiniteMeasure (ρ e) :=
    laws_fin h.law (zero_lt_one.trans_le h.one) q (.specified J ξ cut) F₀ use
  obtain ⟨f,T,E,g,mf,hT,hE,hg,g₁,eq,pr,g₂,m₁⟩ :=
    receipt ((Measure.pi ρ).prod volume) live x₀ (zero_lt_one.trans_le h.one) m lu mr (mg.comp focus_meas)
  have j := sur.vol m hT mf hg fixed g₂
  rw [← mul_assoc] at j
  exact ⟨f,mf,g₁,eq.le.trans (j.trans (mul_le_mul_right ((lintegral_mono_ae m₁).trans
    (restrict_fee h co tree held span away root paid onJ c lk snd sub fixed lt hE mg pr test)) _))⟩

end
end CoulombR3.Section3.Specification

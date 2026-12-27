import CoulombR3.Section3.PlainBoxes
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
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

def mixed (H : Full n) : Sym2 (Fin n) → Measure ℝ := Pins.along H (fun _ => volume)
instance mixed_sigma (H : Full n) (e : Sym2 (Fin n)) : SigmaFinite (mixed H e) := by
  unfold mixed Pins.along
  split <;> infer_instance

def reference (H : Full n) := Measure.pi (mixed H)
instance reference_sigma (H : Full n) : SigmaFinite (reference H) := by
  unfold reference
  infer_instance

theorem dominated (w : Request r B A ε D₀ Z b₀ k i hn hc m₀) :
    Pins.timeProduct (clocks B A hn hc) H ≪ reference H := by
  let l := labels hn hc
  let d₁ := fun (e : Sym2 (Fin n)) t =>
    if e ∈ H.edgeSet then density B A (fun _ => P.t₁) (l e).left (l e).right (history P 0,t)
    else 1
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have md (e) : Measurable (d₁ e) := by
    unfold d₁
    by_cases t : e ∈ H.edgeSet
    · simp only [t,↓reduceIte]
      exact (density_meas p B A measurable_const _ _).comp (measurable_const.prodMk measurable_id)
    simp only [t,↓reduceIte]
    exact measurable_const
  have fd (e t) : d₁ e t ≠ ⊤ := by
    unfold d₁
    split
    · exact density_fin _ _ _ _ _ _
    simp
  have eq : Pins.along H (clocks B A hn hc) =
      fun e => (mixed H e).withDensity (d₁ e) := by
    funext e
    by_cases t : e ∈ H.edgeSet
    · simp only [mixed,Pins.along,d₁,t,↓reduceIte]
      exact (time_measure (physical w.phys.first)
        ((prefix_info w.phys.first).2.2.2.trans B.hT_le_one) B A
        (τ:=fun _ => P.t₁) rfl (l e).left (l e).right).symm
    simp [mixed,Pins.along,d₁,t,withDensity_const]
  rw [Pins.timeProduct,eq,density_pi _ d₁ md fd]
  exact withDensity_absolutelyContinuous _ _

end
end CoulombR3.Section3.FirstEquality

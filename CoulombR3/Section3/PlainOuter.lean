import CoulombR3.Section3.PlainSections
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

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}

def coefficient (r : Coordinates.Range) (H : Full n) (g : ℕ) :=
  (40:ℝ)^H.edgeSet.ncard * (n:ℝ)^(r.ζ*g)

def billed (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (H : Full n)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (g : ℕ) :=
  Pins.retainedCost (Pins.actualF (labels hn hc) r.ν) (plain29 g)
    ((n:ℝ)^r.ζ) (Section3.total B A (labels hn hc)) H

lemma billed_nonneg : 0 ≤ billed r B A H hn hc g := by
  unfold billed Pins.retainedCost Pins.outerWeight
  exact mul_nonneg (by positivity) (mul_nonneg (by unfold plain29; split <;> simp)
    (capFactor_pos ..).le)

lemma billed_cost (ap : 0 < A) (w : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (s : Result r B A k i hn hc m₀ q) :
    ENNReal.ofReal (billed r B A H hn hc g) *
      (∏ e ∈ omitted q, ENNReal.ofReal (weights B A hn hc e)) ≤
        ENNReal.ofReal (coefficient r H g) := by
  have a := (physical w.phys.first).size
  have h : 3 ≤ P.N := by rw [a]; exact_mod_cast hn
  have z : 0 ≤ r.ζ := by linarith [r.hz,r.p.hlam_pos]
  have e : Section3.total B A (labels hn hc) = weights B A hn hc :=
    funext fun _ => (omega_weight w.phys.first h ap _).symm
  rw [← ENNReal.ofReal_prod_of_nonneg (f:=weights B A hn hc) (fun j _ => measureReal_nonneg),
    ← ENNReal.ofReal_mul billed_nonneg]
  apply ENNReal.ofReal_le_ofReal
  unfold billed Pins.retainedCost Pins.outerWeight coefficient
  rw [e,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold plain29
  split
  next u =>
    have le : ((omitted q).card:ℝ) ≤ g := by
      rw [← u,rank_split s.sub.2 s.tree]
      exact_mod_cast Nat.le_add_right _ _
    rw [one_mul,← a]
    exact (lemma_3_13_chordfactor w s).2.trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith) (mul_le_mul_of_nonneg_left le z))
  simp only [zero_mul]
  positivity

theorem section_charge (ap : 0 < A) (w : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (s : Result r B A k i hn hc m₀ q) (e : τ (history P 0) = P.t₁)
    (h : covering q E R (history P 0)) (o : Orientation q) (m : MeasurableSet R)
    (g : ℕ) :
    ENNReal.ofReal (billed r B A H hn hc g *
      (Pins.timeProduct (clocks B A hn hc) H).real (Prod.mk (history P 0) ⁻¹' E)) ≤
      ENNReal.ofReal (coefficient r H g) * sectionMass B A τ o R (history P 0) := by
  have fin := clocks_finite w
  let y := history P 0
  have b : MeasurableSet (Prod.mk y ⁻¹' R) := m.preimage (measurable_const.prodMk measurable_id)
  have v : (Pins.timeProduct (clocks B A hn hc) H) (Prod.mk y ⁻¹' E) ≤
      ((Pins.timeProduct (clocks B A hn hc) H).map (project q)) (Prod.mk y ⁻¹' R) := by
    rw [Measure.map_apply (project_meas q) b]
    exact measure_mono_ae ((dominated w).ae_le h)
  rw [physical_projection w s e o,smul_apply,smul_eq_mul] at v
  rw [ENNReal.ofReal_mul billed_nonneg,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine (mul_le_mul_right v _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul' (billed_cost ap w s) le_rfl

end
end CoulombR3.Section3.FirstEquality

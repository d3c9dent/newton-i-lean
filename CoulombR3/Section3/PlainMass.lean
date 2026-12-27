import CoulombR3.Section3.PlainVolume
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

def slowLoss (r : Coordinates.Range) := -(2/3:ℝ)+15*r.p.nu

structure Stable (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (n : ℕ) : Prop where
  law : UniformFees r B U A n
  slow : volume.withDensity (slowMeasure r B U n) univ ≤ ENNReal.ofReal ((n:ℝ)^slowLoss r)
  large : 3 ≤ n

theorem stable (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (ap : 0 < A) : ∀ᶠ n : ℕ in atTop, Stable r B U A n := by
  have z := slowRad_pos U (zero_lt_one.trans_le (boundsR B.toVlasovBackground r.β).1)
  have e := (tendsto_rpow_atTop r.p.hnu_pos).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform_fees r B U ap,eventually_ge_atTop 3,
    e.eventually (eventually_ge_atTop (slowVol B.Tbar B.T (slowRad U (sizeR r B))))] with n h p l
  have a : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨h,slow_mass a B.hT B.hTbar z l,p⟩

lemma Stable.one (h : Stable r B U A n) : 1 ≤ (n:ℝ) := by
  have := h.large; exact_mod_cast (show 1 ≤ n by omega)

def unitFee (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) :=
  ENNReal.ofReal (ceiling r B A)

lemma unit_le (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) :
    1 ≤ unitFee r B A := ENNReal.one_le_ofReal.mpr (le_max_left ..)

theorem Stable.edge (h : Stable r B U A n) (m₀ : Mode H) (F₀ : Set (Sym2 (Fin n)))
    (use : Set (Ed q)) (j : Ed q) :
    laws r B U A q m₀ F₀ use j univ ≤ unitFee r B A *
      (if discounted F₀ q use j then ENNReal.ofReal ((n:ℝ)^slowLoss r) else 1) := by
  split
  · rename_i a
    unfold laws pinLaw TreeVolume.tariff
    rw [ite_eq_right a.1,ite_eq_left a.2]
    exact h.slow.trans (le_mul_of_one_le_left' (unit_le r B A))
  rename_i a
  rw [mul_one,refund (zero_lt_one.trans_le h.one),rebate,ite_eq_right a,one_smul]
  exact (h.law q m₀ F₀ use j).mass

theorem Stable.group (h : Stable r B U A n) (m₀ : Mode H) (F₀ : Set (Sym2 (Fin n)))
    {I : Type} [Fintype I] (use : Set (Ed q)) (e : I → Ed q) :
    Measure.pi (fun j => laws r B U A q m₀ F₀ use (e j)) univ ≤
      unitFee r B A ^ Fintype.card I * ENNReal.ofReal ((n:ℝ)^(slowLoss r * taxCount F₀ q use e)) := by
  have fin := laws_fin h.law (zero_lt_one.trans_le h.one) q m₀ F₀ use
  rw [Measure.pi_univ]
  refine (Finset.prod_le_prod (fun j _ => h.edge m₀ F₀ use (e j))).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Finset.prod_filter,
    Finset.prod_const,Real.rpow_mul_natCast (Nat.cast_nonneg n),ENNReal.ofReal_pow
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  rfl
end
end CoulombR3.Section3.FirstEquality

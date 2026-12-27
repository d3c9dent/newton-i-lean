import CoulombR3.Section3.ResidenceBulk
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

def Isolated (U : Pins.Calibration) (B : ExtendedBackground) (e : LocalEdge P) :=
  e.IsolatedAtSpeed B.toVlasovBackground U.ε

def SmallFor (P : GroupSystem n) (U : Pins.Calibration) (B : ExtendedBackground) (A κ : ℝ) :=
  ∀ e : LocalEdge P,
    (∀ f : LocalEdge P, e.Adj f →
      Section3.weight B A f ≤ P.N^(1-κ)*e.initialScale^2) → Isolated U B e

lemma impulse (hp : 0 < N)
    (cp : 0 ≤ C) (qp : 0 < q) (t : 0 < u)
    (x : (C^2*A/u^2)*Real.log N ≤ N^κ) :
    C * Real.sqrt (A*Real.log N*(N^(1-κ)*q^2)/N) ≤ u*q := by
  have e : N^(1-κ) = N/N^κ := by rw [Real.rpow_sub hp,Real.rpow_one]
  rw [← Real.sqrt_sq cp,← Real.sqrt_mul (sq_nonneg _),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [e, mul_pow]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < u^2)] at x
  have hn := Real.rpow_pos_of_pos hp κ
  field_simp
  linarith only [x]

lemma small_for (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (ap : 0 < A) (pos : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : GroupSystem n, r.Prefixes B A P → SmallFor P U B A κ := by
  let k := 2*(bulkK0 r.β : ℝ)*bulkTraceConst B.toVlasovBackground r.β
  have kp : 0 ≤ k := by unfold k; positivity [bulkTraceConst_pos B.toVlasovBackground r.β]
  obtain ⟨C,_,cp,_,n₀,ok⟩ := proposition_bulk_proof B.toVlasovBackground r.β r.γ
    r.hβ r.hβγ r.hγ r.C r.hC A ap r.c r.hc
  obtain ⟨m₀,cut⟩ := bulk_exists_log_pow_le_rpow pos 1 (k^2*A/(U.ε/2)^2) (by positivity)
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3,Restoration.bulk_middle r.hγ cp,
    eventually_ge_atTop m₀,
    negligible (c:=2) (by norm_num : -(1/2:ℝ)+1/20 < -(1/3:ℝ)) (half_pos U.he)]
    with n hn n3 m nh u P x e adj
  obtain ⟨_,_,S,sample,s,sys,state,sep,probe,tr,arm,_⟩ := x.first
  obtain ⟨co,groups,rem,_⟩ := ok n hn S sample s P sys state sep probe tr arm
  have l := sys.2.2.2.2.1
  have hN : (3:ℝ) ≤ P.N := by rw [l];exact_mod_cast n3
  have z : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,(physical x.first).nn⟩
  have v := (localPair_trace_of_bulk sys n3 ap groups e.property.2.2 z).1
  have q : 0 < e.initialScale := lt_of_lt_of_le (by positivity [P.hN]) v
  refine ⟨0,z,fun t ht => ?_⟩
  have rr i A₀ (hA : IsBulkAdmissible (bulkStrongGraph P B.T A r.β) (bulkK0 r.β) i A₀)
      (t : ℝ) (ht : t ∈ Icc 0 s) :
      ‖bulkRemainderIntegral B.toVlasovBackground P i A₀ t‖ ≤ Restoration.R (1/20) n :=
    (rem i _ hA t ht.1 ht.2).trans (m t (ht.2.trans (sys.2.1.trans B.hT_le_one)))
  refine (localPairCorrection_of_bulk sys n3 ap B.hTbar co groups rr e
    (fun f h => (omega_weight x.first hN ap f).trans_le (adj f h)) ht).trans ?_
  have cc := cut n nh
  rw [pow_one,←l] at cc
  have hh := impulse P.hN kp q (half_pos U.he) cc
  change 2*Restoration.R _ _ + k*_ ≤ U.ε*e.initialScale
  have zz := mul_le_mul_of_nonneg_left v (half_pos U.he).le
  rw [l] at zz
  change U.ε/2*(n:ℝ)^(-(1/3:ℝ)) ≤ U.ε/2*e.initialScale at zz
  unfold Restoration.R
  linarith only [u,zz,hh]

end Residence

end
end CoulombR3.Section3.TwoChords

import CoulombR3.Section3.SpeedReturnTest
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
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

def Outbound (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n) :=
  ∀ e : LocalEdge P, (e.omega B.T B.Tbar A).real {t | here n ^2 < Pins.scaleAt e t} <
    P.N^(-(1/1000:ℝ))

theorem outbound (w : Coordinates.Range) (B : ExtendedBackground) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : GroupSystem n), w.Prefixes B A P → Outbound B A P := by
  obtain ⟨D,dp,raw⟩ := outreach (bulkKStar w.β) B.L0 1 B.C0 B.Emax B.hL0 zero_le_one
    (zero_lt_one.trans_le B.hC0) B.hEmax
  obtain ⟨_,_,_,_,n₁,bulk⟩ := proposition_bulk_proof B.toVlasovBackground w.β w.γ w.hβ w.hβγ
    w.hγ w.C w.hC A ap w.c w.hc
  obtain ⟨n₂,small⟩ := bulk_exists_log_pow_le_rpow (show (0:ℝ)<1/1000 by norm_num) 3 (4*D/A)
    (by positivity)
  filter_upwards [eventually_ge_atTop n₁,eventually_ge_atTop n₂,eventually_ge_atTop 3] with n h z n3 P p e
  obtain ⟨_,_,S,y,s,sys,state,sep,probe,tr,arm,_⟩ := p.first
  obtain ⟨_,groups,_⟩ := bulk n h S y s P sys state sep probe tr arm
  obtain ⟨m,hm,U,i,j,N,t,L,G,C₀,M,sim,eq,out⟩ := Pins.point_view sys groups e
  let b := Pins.scaleBudget P.N (1/1000) 1
  have bp : 0 < b := by unfold b Pins.scaleBudget; positivity [P.hN]
  have st : U.t₁ ≤ B.T := t.trans_le (sys.2.2.2.1.trans_le sys.2.1)
  have u := raw m hm U L G C₀ M i j sim B.T B.Tbar A b B.hT st B.hTbar ap bp
  rw [← eq,← out,N] at u
  have pb := Pins.point_bound (d:=1/1000) (C:=D) P.hN one_pos ap
    (by rw [sys.2.2.2.2.1]; exact small n z)
  have law := omega_law e sys.2.2.1 B.hT B.hTbar ap
    (by rw [sys.2.2.2.2.1]; exact_mod_cast n3)
  let := law.finite
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have lb : b ≤ here n^2 := by
    unfold b Pins.scaleBudget here
    rw [Real.one_rpow,mul_one,sys.2.2.2.2.1,←Real.rpow_mul_natCast (zero_le_one.trans pn)]
    exact Real.rpow_le_rpow_of_exponent_le pn (by norm_num)
  refine lt_of_le_of_lt ((measureReal_mono (fun v h => lt_of_le_of_lt lb h)).trans
    (u.trans pb)) ?_
  linarith [Real.rpow_pos_of_pos P.hN (-(1/1000:ℝ))]

end
end CoulombR3.Section3.VelocityTest

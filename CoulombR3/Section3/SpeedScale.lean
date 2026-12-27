import CoulombR3.Section3.SpeedCharge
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
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}
lemma scale_trace {d : ℝ} (dp : 0 < d) (cp : 0 < C) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ M r : ℝ, r ≤ (n:ℝ)^M →
      C * Real.sqrt (A*Real.log n*r/n) ≤ R (2*d+M/2) n := by
  obtain ⟨n₀,v⟩ := bulk_exists_log_pow_le_rpow (show 0 < 4*d by positivity) 1 (C^2*A) (by positivity)
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3] with n hn n3 M r h
  have n1 : (3:ℝ) ≤ n := by exact_mod_cast n3
  have np : 0 < (n:ℝ) := by linarith
  have a := v _ hn
  rw [pow_one] at a
  have lp := log_pos_of_three_le n1
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) np.le)) cp.le) ?_
  rw [← Real.sqrt_sq cp.le,← Real.sqrt_mul (sq_nonneg C),Real.sqrt_le_iff]
  refine ⟨(Rp _ np).le,?_⟩
  unfold Restoration.R
  rw [← Real.rpow_mul_natCast np.le]
  calc
    _ = C^2*A*Real.log n * (n:ℝ)^M/n := by ring
    _ ≤ (n:ℝ)^(4*d) * (n:ℝ)^M/n := by gcongr
    _ = _ := by
      rw [← Real.rpow_add np,← Real.rpow_sub_one np.ne']
      congr 1; push_cast; ring

structure Scale (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (P : GroupSystem n) : Prop where
  rem : ∀ i, ∀ t ∈ Icc 0 P.t₁, ‖bulkRemainderIntegral B.toVlasovBackground P i
    (strong w B A P i) t‖ ≤ R (2*w.γ) n
  card : ∀ i, (strong w B A P i).card < 2*bulkK0 w.β
  trace : ∀ M : ℝ, ∀ i j, i ≠ j → bulkWeight P B.T A i j ≤ (n:ℝ)^M → ∀ t ∈ Icc 0 P.t₁,
    P.I_int i j (Icc 0 t) ≤ R (2*w.γ+M/2) n

theorem scales (w : Coordinates.Range) (B : ExtendedBackground) (ap : 0 < A)
 :
    ∀ᶠ n : ℕ in atTop, ∀ P : GroupSystem n, w.Prefixes B A P → Scale w B A P := by
  have h : w.γ < 2*w.γ := by linarith [w.hβ,w.hβγ]
  obtain ⟨C,_,cp,_,n₀,ok⟩ := proposition_bulk_proof B.toVlasovBackground w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A ap w.c w.hc
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3,bulk_middle h cp,
    scale_trace (w.hβ.trans w.hβγ) (bulkTraceConst_pos B.toVlasovBackground w.β)
      ap] with n hn n3 m q P x
  obtain ⟨_,_,S,sample,s,sys,state,sep,probe,tr,arm,_⟩ := x.first
  obtain ⟨co,groups,rem,_⟩ := ok n hn S sample s P sys state sep probe tr arm
  have f := sys.2.2.2.1
  have l := sys.2.2.2.2.1
  have a := isBulkAdmissible_bulkStrongNeighbors _ w.β w.hβ co
  refine ⟨?_,fun i => (a i).2.2,?_⟩
  · intro i t ht
    exact (rem i _ (a i) t ht.1 (ht.2.trans_eq f)).trans
      (m t (ht.2.trans (f.trans_le (sys.2.1.trans B.hT_le_one))))
  intro M i j ne h t ht
  apply (localPair_trace_of_bulk sys n3 ap groups ne ht).2.trans
  rw [l]
  exact q M _ h

end
end CoulombR3.Section3.VelocityTest

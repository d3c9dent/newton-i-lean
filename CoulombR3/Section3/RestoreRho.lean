import CoulombR3.Section3.RestoreBudget
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size
variable {N α β γ σ : ℝ}

lemma bulk_middle (h : γ < d) (c : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ t ≤ (1:ℝ),
      C*probeLog n*Real.sqrt (probeH n)*bulkRho n γ t ≤ R d n := by
  have h' : 0 < (d-γ)/2 := by linarith
  obtain ⟨n₀,q⟩ := bulk_exists_log_pow_le_rpow h' 1 C c.le
  filter_upwards [exp_mid h',eventually_ge_atTop n₀,eventually_ge_atTop 3] with n v hn n3 t ht
  have n1 : (3:ℝ) ≤ n := by exact_mod_cast n3
  have n0 : 0 < (n:ℝ) := by linarith
  have lp : 1 < probeLog n := one_lt_log_of_three_le n1
  have l : 0 < probeLog n := zero_lt_one.trans lp
  have z := q n hn
  rw [pow_one] at z
  have a : Real.sqrt (probeH n) ≤ 1 := Real.sqrt_le_one.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos lp.le (by norm_num))
  unfold bulkRho R
  calc
    _ ≤ (n:ℝ)^((d-γ)/2)*1*((n:ℝ)^(-(1/2:ℝ)+γ)*(n:ℝ)^((d-γ)/2)) := by
      have r := v t ht
      gcongr
      exact z
    _ = _ := by rw [mul_one,← Real.rpow_add n0,← Real.rpow_add n0]; congr 1; ring

def strong (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (P : GroupSystem n) (i : Fin n) := bulkStrongNeighbors (bulkStrongGraph P B.T A w.β) i
structure Ready (w : Coordinates.Range) (B : ExtendedBackground) (A η : ℝ)
    (P : GroupSystem n) : Prop where
  rem : ∀ i, ∀ t ∈ Icc 0 P.t₁, ‖bulkRemainderIntegral B.toVlasovBackground P i
    (strong w B A P i) t‖ ≤ R η n
  card : ∀ i, (strong w B A P i).card < 2*bulkK0 w.β
  trace : ∀ i j, i ≠ j → bulkWeight P B.T A i j ≤ (n:ℝ)^η → ∀ t ∈ Icc 0 P.t₁,
    P.I_int i j (Icc 0 t) ≤ R η n

theorem ready (w : Coordinates.Range) (B : ExtendedBackground) (ap : 0 < A)
    (h : w.γ < d) :
    ∀ᶠ n : ℕ in atTop, ∀ P : GroupSystem n, w.Prefixes B A P → Ready w B A d P := by
  obtain ⟨C,_,cp,_,n₀,ok⟩ := proposition_bulk_proof B.toVlasovBackground w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A ap w.c w.hc
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3,bulk_middle h cp,
    trace_middle (w.hβ.trans (w.hβγ.trans h)) (bulkTraceConst_pos B.toVlasovBackground w.β)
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
  intro i j ne h t ht
  apply (localPair_trace_of_bulk sys n3 ap groups ne ht).2.trans
  rw [l]
  exact q _ h

end
end CoulombR3.Section3.Restoration

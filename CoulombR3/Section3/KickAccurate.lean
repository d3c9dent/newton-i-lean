import CoulombR3.Section3.KickPhysical
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

namespace Kick
variable {e : LocalEdge P} {F : PulseProfile P e.left e.right} {s a N : ℝ} {l : LocalTestParams}
lemma trace_light (cp : 0 < C) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, r ≤ (n:ℝ)^(7/10:ℝ) →
      C * Real.sqrt (A*Real.log n*r/n) ≤ R (3/8) n := by
  obtain ⟨n₀,v⟩ := bulk_exists_log_pow_le_rpow (by norm_num : (0:ℝ)<1/20) 1 (C^2*A) (by positivity)
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3] with n hn n3 r h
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
    _ = C^2*A*Real.log n * (n:ℝ)^(7/10:ℝ)/n := by ring
    _ ≤ (n:ℝ)^(1/20:ℝ) * (n:ℝ)^(7/10:ℝ)/n := by gcongr
    _ = _ := by
      rw [← Real.rpow_add np,← Real.rpow_sub_one np.ne']
      congr 1; push_cast; ring

structure Accurate (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (P : GroupSystem n) : Prop where
  rem : ∀ i, ∀ t ∈ Icc 0 P.t₁, ‖bulkRemainderIntegral B.toVlasovBackground P i
    (strong w B A P i) t‖ ≤ R (3/8) n
  card : ∀ i, (strong w B A P i).card < 2*bulkK0 w.β
  trace : ∀ i j, i ≠ j → bulkWeight P B.T A i j ≤ (n:ℝ)^(7/10:ℝ) → ∀ t ∈ Icc 0 P.t₁,
    P.I_int i j (Icc 0 t) ≤ R (3/8) n

theorem accurate (w : Coordinates.Range) (B : ExtendedBackground) (ap : 0 < A)
 :
    ∀ᶠ n : ℕ in atTop, ∀ P : GroupSystem n, w.Prefixes B A P → Accurate w B A P := by
  have h : w.γ < 3/8 := by linarith [w.hγ]
  obtain ⟨C,_,cp,_,n₀,ok⟩ := proposition_bulk_proof B.toVlasovBackground w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A ap w.c w.hc
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3,bulk_middle h cp,
    trace_light (bulkTraceConst_pos B.toVlasovBackground w.β)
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

end Kick

end
end CoulombR3.Section3.TreeVolume

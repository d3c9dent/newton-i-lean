import NewtonI.TwoChords.DoubleImproved
import NewtonI.Interval.Hit
import CoulombR3.Section3.ResidencePast

open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords.Residence
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Weights
open NewtonI.Coarse (phaseAt)
open NewtonI.Spread (Short shortTime)
open CoulombR3.Section3.TwoChords.Residence (geometric negative_time)

set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 4500

variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
    {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z : Fin A.n}
    {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {s t t' p q Q H W a b d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3} {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}


lemma positive_time (F : Pulse) (hc : 0 < C)
    (d : ∀ j, F.distBound (dyad j) C (F.J ∩ F.shell j))
    (pq : 0 < q) (lo : ∀ t ∈ F.J, q ≤ F.q t) (p : ℝ) (hp : 0 < p) :
    volume {t ∈ F.J | F.r t ≤ p} ≤ ENNReal.ofReal (2*C*p/q) := by
  obtain ⟨k,lk,uk,_⟩ := exists_dyadic_shell pq
    ((lo 0 ⟨le_rfl,F.origin⟩).trans (F.scale_upper _ ⟨le_rfl,F.origin⟩))
  let f := fun n : ℕ => (F.J ∩ F.shell (k-n)) ∩ {t | F.r t ≤ p ∧ n ≤ k}
  rw [show 2*C*p/q = 2*(C*p/q) by ring]
  refine geometric (f:=f) (by positivity) ?_ ?_
  · rintro t ⟨mt,vt⟩
    obtain ⟨j,_,l,w⟩ := F.exists_bin (F.scale_lower _ mt) (F.scale_upper _ mt)
    have h : j ≤ k := by
      by_contra! r
      have z : dyad j ≤ dyad k/2 := Pulse.dyad_step r
      have x := (lo t mt).trans (w.trans z)
      rw [pow_succ,mul_inv,←div_eq_mul_inv] at lk
      exact (not_lt_of_ge x) lk
    refine mem_iUnion.mpr ⟨k-j,⟨mt,?_⟩,vt,Nat.sub_le _ _⟩
    rw [Nat.sub_sub_self h,F.scale_in_shell mt]
    exact ⟨l,w⟩
  intro n
  by_cases v : n ≤ k
  · refine (measure_mono ?_).trans ((d (k-n) p hp).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact fun t ht => ⟨ht.1,ht.2.1⟩
    rw [inv_pow,←div_eq_mul_inv,div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have h : dyad (k-n) = ((2:ℝ)^k)⁻¹ * 2^n := by
      unfold dyad LocalEdge.dyadicScale
      rw [← Nat.sub_add_cancel v, Nat.add_sub_cancel,pow_add,mul_inv, mul_assoc,
        inv_mul_cancel₀ (by positivity), mul_one]
    rw [h]
    exact mul_le_mul_of_nonneg_right uk (by positivity)
  have em : f n = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => v h.2.2)
  rw [em,measure_empty]; exact bot_le


end
end NewtonI.TwoChords.Residence


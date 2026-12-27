import CoulombR3.Section3.MarkedStamp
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
open Spread VelocityTest Anchor Reduction Coordinates


variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

variable {z z' : PhasePoint} {a₀ b₀ bM W' J₁ d' η : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {o : Option (LocalEdge P)}
    {w₀ : ℝ≥0∞} {j₀ : RoughPin}
open Residence
namespace Paper

variable (facts : Facts r B U A P) (neq : i ≠ j) (ht : t ∈ Icc (-B.Tbar) P.t₁)
    (samp : Sample N a₀ R B.T B.Tbar A) (sz : P.N = N)

include facts neq ht samp sz

lemma tree_point (z₀ : z = Restoration.castPin t (realPhase P i j t))
    (live : TreeVolume.free N a₀ R B.Tbar B.T A (t,z) ≠ 0) :
    ∃ p q, Stamp P i j N R (fee N B.T B.Tbar A R) (opening r B R)
      p q z (TreeVolume.free N a₀ R B.Tbar B.T A (t,z)) := by
  subst z N
  rw [TreeVolume.free,pre_cast] at live ⊢
  split at live
  · rename_i m
    rw [ite_eq_left m]
    exact ⟨_,_,stamp_raw facts neq samp.rad ht (samp.actual m live le_rfl).2⟩
  exact (live rfl).elim

lemma tree_bridge (lo : N⁻¹ ≤ boxScaleP0 N d) (hi : boxScaleP0 N d ≤ N^(-(1/3:ℝ)))
    (close : ‖z - Restoration.castPin t (realPhase P i j t)‖ ≤ 2*boxScaleP0 N d)
    (live : bridge N d R B.Tbar B.T (t,z) ≠ 0) :
    ∃ p q, Stamp P i j N R (fee N B.T B.Tbar A R) (opening r B R) p q z
      (bridge N d R B.Tbar B.T (t,z)) := by
  subst N
  have u : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 facts.start.2⟩
  have m : -1 ≤ t := le_trans (neg_le_neg (B.hTbar_le.trans B.hT_le_one)) ht.1
  have a := bridge_point samp lo hi m close live
  have low := facts.lower i j neq _ u
  have x := facts.raw_le neq u
  have kp := zero_lt_one.trans_le samp.rad
  have k := open_high r B R
  have p : 1 ≤ opening r B R := by linarith [samp.rad]
  have y : rawC B r + 3 ≤ opening r B R := open_raw ..
  have v := bound_q (z:=realPhase P i j t) P.hN samp.rad hi low (M:=rawC B r) x m close
  obtain ⟨d₁,d₂,_⟩ := reach_estimates samp.one samp.rad hi m close
  have pp : 0 < driftRadius P.N d (t,z) :=
    add_pos_of_pos_of_nonneg (boxScaleP0_pos P.hN) (reach_nn _)
  have qq := bridgeScale_pos P.hN d R z
  refine ⟨driftRadius P.N d (t,z),bridgeScale P.N d R z,Stamp.make (i:=i) (j:=j) a ⟨pp,qq,a.low.trans (le_mul_of_one_le_left qq.le p),pin t,u,
    d₁.trans (mul_le_mul_of_nonneg_right (by linarith [samp.rad]) pp.le),
    v.trans (mul_le_mul_of_nonneg_right y ((Real.rpow_pos_of_pos P.hN _).le.trans low)),
    d₂.trans (mul_le_mul_of_nonneg_right k qq.le)⟩ (by linarith [samp.rad])⟩

end Paper

end
end CoulombR3.Section3.TwoChords

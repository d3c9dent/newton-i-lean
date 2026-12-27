import CoulombR3.Section3.ResidenceTheorem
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

def driftRadius (N d : ℝ) (j : RoughPin) := boxScaleP0 N d + bridgeReach j

lemma reach_lower (pn : 0 < N) (ht : -1 ≤ t)
    (c : ‖z' - Restoration.castPin t z‖ ≤ 2*boxScaleP0 N d) :
    ‖z.1‖ ≤ 4*driftRadius N d (t,z') ∧ ‖z.2‖ ≤ ‖z'.2‖ + 2*boxScaleP0 N d := by
  have u : |min t 0| ≤ 1 := abs_le.mpr ⟨le_min ht (by norm_num), (min_le_right ..).trans zero_le_one⟩
  have l : |min t 0| * ‖z'.2‖ ≤ bridgeReach (t,z') := by
    unfold bridgeReach;dsimp only;rw [min_eq_right u];exact le_max_right ..
  have p : ‖z'.1‖ ≤ bridgeReach (t,z') := reach_pos (t,z')
  have m := boxScaleP0_pos (d:=d) pn
  have a : ‖(Restoration.castPin t z).1 - z'.1‖ ≤ 2*boxScaleP0 N d := by
    rw [norm_sub_rev];exact (norm_fst_le _).trans c
  have b : ‖z.2 - z'.2‖ ≤ 2*boxScaleP0 N d := by
    rw [norm_sub_rev];exact (norm_snd_le _).trans c
  have v := (norm_le_norm_sub_add _ _).trans (add_le_add b (le_refl ‖z'.2‖))
  refine ⟨?_,by linarith⟩
  have r := (norm_le_norm_sub_add _ _).trans (add_le_add a p)
  have y := mul_le_mul_of_nonneg_left v (abs_nonneg (min t 0))
  have e : ‖z.1‖ ≤ ‖(Restoration.castPin t z).1‖ + |min t 0| * ‖z.2‖ := by
    rw [←Real.norm_eq_abs,← norm_smul]
    simpa only [Restoration.castPin,add_sub_cancel_right] using
      norm_sub_le (z.1 + min t 0 • z.2) (min t 0 • z.2)
  have z₀ := mul_le_mul_of_nonneg_right u m.le
  unfold driftRadius
  linarith only [e,r,y,l,z₀,(norm_nonneg _).trans p]

lemma reach_estimates (n₁ : 1 ≤ N) (r : 1 ≤ R)
    (high : boxScaleP0 N d ≤ N^(-(1/3:ℝ))) (ht : -1 ≤ t)
    (c : ‖z' - Restoration.castPin t z‖ ≤ 2*boxScaleP0 N d) :
    let p := driftRadius N d (t,z')
    let q := bridgeScale N d R z'
    ‖z.1‖ ≤ 4*p ∧ ‖z.1‖+‖z.2‖ ≤ (4*(R+4)+3)*q ∧
      p ≤ (R+4)*q ∧ ‖z'.1‖ ≤ p ∧ ‖z'.2‖ ≤ q := by
  intro p q
  have pn := zero_lt_one.trans_le n₁
  have sp := bridgeScale_pos pn d R z'
  have x : (boxScaleP0 N d + ‖z'.1‖)/(R+4) ≤ q :=
    (le_max_right ..).trans (le_max_right ..)
  have w := (div_le_iff₀' (by linarith : 0 < R+4)).mp x
  have f : boxScaleP0 N d ≤ q := high.trans ((le_max_left ..).trans (le_max_right ..))
  have v : ‖z'.2‖ ≤ q := le_max_left ..
  have m := boxScaleP0_pos (d:=d) pn
  have l : p ≤ (R+4)*q := by
    unfold p driftRadius bridgeReach
    dsimp only
    rw [add_max]
    refine max_le w ?_
    have y := (mul_le_of_le_one_left (norm_nonneg z'.2) (min_le_left 1 |min t 0|)).trans v
    have e : 0 < q := sp
    nlinarith
  obtain ⟨a,b⟩ := reach_lower pn ht c
  have y : ‖z'.1‖ ≤ p := (reach_pos (t,z')).trans (le_add_of_nonneg_left m.le)
  change ‖z.1‖ ≤ 4*p at a
  exact ⟨a,by linarith only [a,b,v,f,l],l,y,v⟩

end Paper

end
end CoulombR3.Section3.TwoChords

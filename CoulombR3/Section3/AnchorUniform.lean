import CoulombR3.Section3.AnchorTransport
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}

namespace Frame
variable (h : Frame D I)

variable {φ : V → Fin n} {m₁ : Bool} {D₁ : ℝ}

lemma smooth_bounded (fld : Kick.Field B L) (z : PhasePoint) (ht : t ∈ Kick.span B) :
    ‖Lag.move B L t z‖ ≤ 2*‖Lag.move B L 0 z‖+B.L0 := by
  let X : RoughLeg (Kick.span B) L.value 0 :=
    RoughLeg.ofSpatialFlow L (Kick.zero B) integrableOn_zero z
  have a := Kick.zero B
  rw [Lag.move_at ht,Lag.move_at a]
  change ‖Kick.path X t‖ ≤ 2*‖Kick.path X 0‖+B.L0
  have d (s) (hs : s ∈ Kick.span B) : |s-0| ≤ 1 := by
    rw [sub_zero,abs_le]; constructor <;> linarith [hs.1,hs.2,B.hTbar_le,B.hT_le_one]
  have v (s) (hs : s ∈ Kick.span B) : ‖X.v s‖ ≤ ‖Kick.path X 0‖+B.L0 := by
    refine (norm_le_norm_sub_add (X.v s) (X.v 0)).trans ?_
    rw [X.v_equation _ a _ hs,add_comm]
    refine add_le_add (norm_snd_le (Kick.path X 0)) ?_
    simp only [Pi.zero_apply,add_zero]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r _ => (L.value_bound _ _).trans_eq fld.bound)).trans
        (mul_le_of_le_one_right B.hL0 (d _ hs))
  refine max_le ?_ ((v t ht).trans (by linarith [norm_nonneg (Kick.path X 0)]))
  have g := norm_le_norm_sub_add (X.x t) (X.x 0)
  rw [X.x_equation _ a _ ht] at g
  refine g.trans ((add_le_add
    ((intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s m => v s (uIcc_subset_Icc a ht (uIoc_subset_uIcc m)))).trans
        (mul_le_of_le_one_right (add_nonneg (norm_nonneg _) B.hL0) (d _ ht)))
    (norm_fst_le (Kick.path X 0))).trans_eq ?_)
  ring

def reach (B : ExtendedBackground) (r : Coordinates.Range) (U : Pins.Calibration) :=
  max (phaseCap B (sourceCap B r U)) (2*(1+sizeR r B)+B.L0)

lemma reach_one (B : ExtendedBackground) (r : Coordinates.Range) (U : Pins.Calibration) :
    1 ≤ reach B r U := (by linarith [size_one r B,B.hL0] :
      (1:ℝ) ≤ 2*(1+sizeR r B)+B.L0).trans (le_max_right ..)

lemma uniform (fld : Kick.Field B L)
    (b : ∀ t ∈ Kick.span B, ‖X t‖ ≤ phaseCap B (sourceCap B r U))
    (c : ∀ y, ‖h.walk B L X p y 0‖ ≤ 1+sizeR r B)
    (y : V) (t : ℝ) (ht : t ∈ Kick.span B) :
    ‖h.walk B L X p y t‖ ≤ reach B r U := by
  by_cases i : y = h.left
  · rw [i,h.walk_left]
    exact ((norm_fst_le _).trans (b _ ht)).trans (le_max_left ..)
  by_cases j : y = h.right
  · rw [j,h.walk_right]
    exact ((norm_snd_le _).trans (b _ ht)).trans (le_max_left ..)
  have e : h.free y := ⟨i,j⟩
  rw [h.walk_free e]
  refine (smooth_bounded fld _ ht).trans (le_trans ?_ (le_max_right ..))
  rw [← h.walk_free e]
  exact add_le_add (mul_le_mul_of_nonneg_left (c y) (by norm_num)) le_rfl
end Frame

end
end CoulombR3.Section3.Anchor

import CoulombR3.Section3.AnchorBorel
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

lemma smooth_step (z : PhasePoint) (fld : Kick.Field B L) (u : Bound B P i₀ W)
    (pr : r.Prefixes B A P) (hs : s ∈ Icc (-B.Tbar) P.t₁) (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖Lag.move B L t z-actual P i₀ t‖ ≤
      8*amp B * (‖Lag.move B L s z-actual P i₀ s‖+W) := by
  let X : RoughLeg (Kick.span B) L.value 0 :=
    RoughLeg.ofSpatialFlow L (Kick.zero B) integrableOn_zero z
  have ph := physical pr.first
  have f := (prefix_info pr.first).2.2.2
  have a : pin s ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le hs.2 ph.nn⟩
  have b : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 ph.nn⟩
  have j : s ∈ Kick.span B := ⟨hs.1,hs.2.trans f⟩
  have k : t ∈ Kick.span B := ⟨ht.1,ht.2.trans f⟩
  have l : -1 ≤ s := by linarith [hs.1,B.hTbar_le,B.hT_le_one]
  have m : -1 ≤ t := by linarith [ht.1,B.hTbar_le,B.hT_le_one]
  rw [Lag.move_at j,Lag.move_at k,norm_sub_rev,norm_sub_rev _ (actual P i₀ s)]
  change ‖actual P i₀ t-Kick.path X t‖ ≤ 8*amp B*(‖actual P i₀ s-Kick.path X s‖ + W)
  rw [VelocityTest.free_leg X fld j,VelocityTest.free_leg X fld k,actual,actual,←cast_sub]
  have d₁ := shear_gap s (history P (pin s) i₀) (Kick.path X (pin s)) l
  have d₂ : ‖history P (pin t) i₀-Kick.path X (pin t)‖ ≤ Kick.delta P i₀ X (pin t) :=
    max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have e := le_trans d₂ (VelocityTest.move X fld u pr a b)
  have d₃ : Kick.delta P i₀ X (pin s) ≤
      2*‖history P (pin s) i₀-Kick.path X (pin s)‖ := by
    rw [two_mul]
    exact add_le_add (norm_fst_le (history P (pin s) i₀-Kick.path X (pin s))) (norm_snd_le (history P (pin s) i₀-Kick.path X (pin s)))
  refine (cast_one m _).trans ((mul_le_mul_of_nonneg_left e (by norm_num)).trans ?_)
  have d₄ := d₃.trans (mul_le_mul_of_nonneg_left d₁ (by norm_num))
  have wn := u.nonneg ph
  linarith only [mul_le_mul_of_nonneg_left d₄ (amp_pos B).le,mul_nonneg (amp_pos B).le wn]

end
end CoulombR3.Section3.Anchor

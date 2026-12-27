import NewtonI.Anchor.Borel

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

open NewtonI.Speed (amp amp_one)
open NewtonI.Coarse (vector errAt phaseAt)
open TreeVolume.Kick (cast_sub shear_gap)
variable {φ : V → Fin A.n} {X : ℝ → Pair} {i₀ : Fin A.n}

namespace Frame
variable (h : Frame D I)
lemma smooth_step (z : PhasePoint) (fld : Coarse.Field A B L)
    (u : ∀ t ∈ P.P.J, ‖Restore.dev P i₀ t‖ ≤ W)
    (pr : A.H = bg.H) (hs : s ∈ Icc (-B.Tbar) P.P.s) (ht : t ∈ Icc (-B.Tbar) P.P.s) :
    ‖NewtonI.Lag.move B L t z-phaseAt P i₀ t‖ ≤
      8*amp bg * (‖NewtonI.Lag.move B L s z-phaseAt P i₀ s‖+W) := by
  let X : RoughLeg B.interval L.value 0 :=
    RoughLeg.ofSpatialFlow L B.zero integrableOn_zero z
  have f := P.P.duration.trans_eq fld.time.symm
  have a : pin s ∈ P.P.J := ⟨le_max_right ..,max_le hs.2 P.P.origin⟩
  have b : pin t ∈ P.P.J := ⟨le_max_right ..,max_le ht.2 P.P.origin⟩
  have j : s ∈ B.interval := ⟨hs.1,hs.2.trans f⟩
  have k : t ∈ B.interval := ⟨ht.1,ht.2.trans f⟩
  have d := B.span.trans (fld.time.le.trans A.D.B.hT_le_one)
  have l : -1 ≤ s := (neg_le_neg d).trans hs.1
  have m : -1 ≤ t := (neg_le_neg d).trans ht.1
  rw [NewtonI.Lag.move_at j,NewtonI.Lag.move_at k,norm_sub_rev,norm_sub_rev _ (phaseAt P i₀ s)]
  change ‖phaseAt P i₀ t-vector X t‖ ≤ 8*amp bg*(‖phaseAt P i₀ s-vector X s‖ + W)
  rw [Coarse.Smooth.free_leg X fld j,Coarse.Smooth.free_leg X fld k,phaseAt,phaseAt,←cast_sub]
  have d₁ := shear_gap s (P.P.z (pin s) i₀) (vector X (pin s)) l
  have d₂ : ‖P.P.z (pin t) i₀-vector X (pin t)‖ ≤ errAt P i₀ X (pin t) :=
    max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have d₃ : errAt P i₀ X (pin s) ≤ 2*‖P.P.z (pin s) i₀-vector X (pin s)‖ := by
    rw [two_mul]
    exact add_le_add (norm_fst_le (P.P.z (pin s) i₀-vector X (pin s)))
      (norm_snd_le (P.P.z (pin s) i₀-vector X (pin s)))
  have q : Real.exp (Restore.rate A * |pin t-pin s|) ≤ amp bg := by
    apply Real.exp_le_exp.mpr
    rw [←pr]
    exact mul_le_of_le_one_right (Restore.rate_nn A) (duration (P.P.full a) (P.P.full b))
  have wp := (norm_nonneg _).trans (u _ a)
  have e := (d₂.trans (Coarse.Smooth.advance X fld u a b)).trans
    (mul_le_mul_of_nonneg_right q (add_nonneg (Coarse.err_nn ..) (by positivity)))
  refine (cast_one m _).trans ((mul_le_mul_of_nonneg_left e (by norm_num)).trans ?_)
  rw [←cast_sub]
  change _ ≤ 8*amp bg*(‖castPin s (P.P.z (pin s) i₀-vector X (pin s))‖+W)
  rw [←cast_sub] at d₁
  have hp := zero_le_one.trans (amp_one bg)
  linarith only [mul_le_mul_of_nonneg_left d₁ hp,mul_le_mul_of_nonneg_left d₃ hp,mul_nonneg hp wp]
end Frame

end
end NewtonI.Anchor



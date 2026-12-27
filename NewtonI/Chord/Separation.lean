import NewtonI.Chord.Both

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}

open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

variable {e f : Physical.Edge A.n}
open scoped Sym2

open NewtonI.Coarse (phaseAt)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

open Pivot NewtonI.Anchor.Mount
namespace Actual
variable {h : Mount t₁} {y : Input h.slot} [Short B]
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (g : Ready bg P)
  (mild : Mild P e fixed) (pr : A.H = bg.H) (fld : Coarse.Field A B L) (back : a₀ = B.Tbar)
  (nest : Nested t₁) (loc : Local tm)
  (cert : h.Witness B fixed L P mode (focus t₁.J z₀).1 y)

  (mtch : Physical.Matches bg A A.n) (tr : P.traceSize) (li : P.light)
  {C₁ k₀ : ℝ} (f₁ : Rates k₀ W C₁ H₁ P.N) (cl : Clear h.toFrame (gap P.N) (floorV P.N) y)
  {a₂ : t₁.J.verts × t₁.J.verts}

include g in
lemma slow_sep (ht : t ∈ P.P.J) (iso : P.G.isolated P.L e) (slow : P.G.fuse P.L e) :
    P.G.Q e * gap P.N ≤ (P.G.path e).r t := by
  have d := Anchor.nu_gap bg
  norm_num [mu₁] at d
  by_cases tiny : P.P.tiny e
  · have l := (P.binary_track g.stop tiny).lower t ht
    have c : A.b ^ 21 * gap P.N ≤ 1 := by
      have z := pow_le_pow_left₀ A.bp.le ((wallet_mono bg A.b1).trans g.pay) 21
      refine (mul_le_mul_of_nonneg_right z (Real.rpow_nonneg P.nn.le _)).trans ?_
      rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn]
      apply Real.rpow_le_one_of_one_le_of_nonpos P.one
      push_cast;linarith
    apply le_of_mul_le_mul_right _ (pow_pos A.bp 20)
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (P.binary_Q tiny) (Real.rpow_nonneg P.nn.le _))
        (pow_nonneg A.bp.le _)) ?_
    rw [show A.S*A.b*gap P.N*A.b^20 = A.S*(A.b^21*gap P.N) by ring]
    refine (mul_le_of_le_one_right A.D.hs.le c).trans ?_
    rw [A.scale];exact l
  have w := g.slow_radius (e:=e) ⟨iso,tiny⟩ slow
  rw [P.arc_p g.stop ⟨iso,tiny⟩] at w
  have b : P.G.Q e ≤ P.N^(-(1/3:ℝ)+nu bg) := by rw [←g.coeff]; exact slow
  refine (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg P.nn.le _)).trans
    (le_trans ?_ (w.trans (P.G.minimal e _ ht)))
  rw [←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith)

include mtch g in
lemma quick_sep (ht : t ∈ P.P.J) (iso : P.G.isolated P.L e) (near : Booked P bg e s)
    (diff : gap P.N < |t - pin s|) :
    P.G.Q e * gap P.N ≤ breadth bg A.b * (P.G.path e).r t := by
  have d : Physical.Prefix.profilePower A = bg.p := by
    rw [Physical.Prefix.profilePower,mtch.2.1,mtch.2.2.1];rfl
  have b : P.C ≤ wallet bg A.b := by
    unfold Trial.C Settings.C
    rw [←P.scale,d]
    exact pow_le_pow_right₀ A.b1 (by unfold Anchor.amount centrePow;omega)
  have p := P.G.QQ e
  have a : |t - pin s| ≤ |t-s| := by
    unfold pin
    rcases le_total 0 s with u|u
    · rw [max_eq_left u]
    rw [max_eq_right u,sub_zero,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr (u.trans ht.1))]
    linarith
  have z := (P.uniform g.stop iso).linear _ ht
  have w : P.G.Q e * (Predict.slack bg A * P.G.h e) = Predict.slack bg A * P.G.p e := by
    change P.G.Q e * (Predict.slack bg A * (P.G.p e / P.G.Q e)) = _
    field_simp
  have k := mul_le_mul_of_nonneg_left (diff.le.trans (a.trans
    ((abs_sub_le t (P.G.τ e) s).trans (add_le_add le_rfl ((abs_sub_comm ..).le.trans near))))) p.le
  rw [mul_add,w] at k
  have pp := (P.G.path e).rad t ht
  have c : P.C + Predict.slack bg A ≤ breadth bg A.b := by
    rw [breadth,pow_succ' _ 2]
    have v := le_self_pow₀ g.wallet_one (by decide : (2:ℕ) ≠ 0)
    exact (show P.C+Predict.slack bg A ≤ 2*wallet bg A.b by linarith only [b,wallet_slack bg A]).trans
      (mul_le_mul (by linarith only [g.large]) v (zero_le_one.trans g.wallet_one) (zero_le_one.trans g.wallet_one))
  refine k.trans ((add_le_add z (mul_le_mul_of_nonneg_left (P.G.minimal e t ht) g.funds.wp.le)).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right c pp.le
end Actual

end
end NewtonI.Chord




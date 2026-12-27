import NewtonI.Anchor.Locations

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

namespace Mount
variable {h : Mount t₁} {y : Input h.slot} [Short B]
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (g : Ready bg P)
  (mild : Mild P e fixed) (pr : A.H = bg.H) (fld : Coarse.Field A B L) (back : a₀ = B.Tbar)
  (nest : Nested t₁) (loc : Local tm)
  (cert : h.Witness B fixed L P mode (focus t₁.J z₀).1 y)

  (mtch : Physical.Matches bg A A.n) (tr : P.traceSize) (li : P.light)

def size (A : Cover.Family) (fixed : Bool) := shell A.M A.D.B.Emax A.b fixed
def breadth (bg : Physical.Background) (b : ℝ) := wallet bg b^3
def widthSlow (bg : Physical.Background) (b N : ℝ) :=
  (breadth bg b + 2) * N^(-(1/3:ℝ)+nu bg)

lemma breadth_pos (bg : Physical.Background) (A : Cover.Family) : 0 < breadth bg A.b :=
  pow_pos (zero_lt_one.trans_le (A.b1.trans (wallet_mono bg A.b1))) _

include g mtch tr li in
lemma relative_bound (iso : P.G.isolated P.L e) (ht : t ∈ P.P.J) :
    ‖P.P.z t e.r-P.P.z t e.l‖ ≤ breadth bg A.b * P.G.Q e := by
  have a := P.uniform g.stop iso
  have d : Physical.Prefix.profilePower A = bg.p := by
    rw [Physical.Prefix.profilePower,mtch.2.1,mtch.2.2.1];rfl
  have b : P.C ≤ wallet bg A.b := by
    unfold Trial.C Settings.C
    rw [←P.scale,d]
    exact pow_le_pow_right₀ A.b1 (by unfold amount centrePow;omega)
  have u := P.unit_C
  have p := P.pos_C
  have q := P.G.QQ e
  have ht₁ := Slow.dist_unit (Slow.unit P ht) (Slow.unit P (P.G.nearest e))
  have hr : (P.G.path e).r (P.G.τ e) ≤ P.C*P.G.Q e :=
    (a.minimal 0 P.P.zero).trans a.initial
  have hr' : P.G.Q e * |t - P.G.τ e| ≤ P.C*P.G.Q e :=
    (mul_le_of_le_one_right q.le ht₁).trans (le_mul_of_one_le_left q.le u)
  have h₁ : ‖P.P.y e.l e.r t‖ ≤ P.C*(P.C*P.G.Q e+P.C*P.G.Q e) :=
    (a.radial t ht).trans (mul_le_mul_of_nonneg_left (add_le_add hr hr') p.le)
  have h₂ : ‖P.P.v e.l e.r t‖ ≤ P.C*(P.C*P.G.Q e) :=
    (Tree.speed_scale g.stop tr li e ht).trans (mul_le_mul_of_nonneg_left (a.high _ ht) p.le)
  have h₃ : 3*P.C^2 ≤ breadth bg A.b := by
    rw [breadth,pow_succ' _ 2]
    exact mul_le_mul (by linarith only [g.large]) (pow_le_pow_left₀ p.le b 2)
      (sq_nonneg _) (zero_le_one.trans g.wallet_one)
  rw [norm_sub_rev]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ q.le)
  exact max_le (h₁.trans (by nlinarith only [mul_nonneg (sq_nonneg P.C) q.le]))
    (h₂.trans (by nlinarith only [mul_nonneg (sq_nonneg P.C) q.le]))

include pic o g mild in
lemma in_size (ht : t ∈ P.P.J) (init : ‖z-P.P.z t e.l‖ ≤ primary P.N) :
    ‖z‖ ≤ size A fixed := by
  have l := (subgraph t₁).edge_vert (show (subgraph t₁).Adj e.l e.r from o.inside)
  exact (norm_le_norm_sub_add ..).trans ((add_le_add (init.trans (primary_one P)) le_rfl).trans
    ((add_comm ..).le.trans (o.bounded pic.guard.2.1 g.toStable mild l ht)))

include pic att o g mild mtch tr li in
lemma in_slow (sl : h.slow)
    (init : ‖x-recorded P e 0‖ ≤ primary P.N) :
    x ∈ rangeBox (size A fixed) (widthSlow bg A.b P.N) := by
  have m := (slow_iff pic att).mp sl
  change P.G.Q e ≤ P.N^(-(1/3:ℝ)+P.L.nu) at m
  rw [g.coeff] at m
  have q := (relative_bound g mtch tr li (o.iso g.stop) P.P.zero).trans
    (mul_le_mul_of_nonneg_left m (breadth_pos ..).le)
  let z₃ := recorded P e 0
  have b : ‖x.1-z₃.1‖ ≤ primary P.N := (norm_fst_le _).trans init
  have c : ‖x.2-z₃.2‖ ≤ primary P.N := (norm_snd_le _).trans init
  refine ⟨in_size pic o g mild P.P.zero b,?_⟩
  rw [widthSlow,add_mul]
  refine (norm_le_norm_sub_add _ (z₃.2-z₃.1)).trans ?_
  rw [sub_sub_sub_comm,add_comm]
  refine add_le_add q ((norm_sub_le ..).trans ((add_le_add c b).trans ?_))
  have d : primary P.N ≤ P.N^(-(1/3:ℝ)+nu bg) :=
    Real.rpow_le_rpow_of_exponent_le P.one
      (by linarith only [nu_pos bg,mu_gap.2.1,mu_gap.2.2])
  rw [two_mul];exact add_le_add d d

end Mount

end
end NewtonI.Anchor


import NewtonI.Spread.Drift
import NewtonI.Spread.Booked
import NewtonI.Speed.Grid

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


open NewtonI.Seed NewtonI.Coordinates
open NewtonI.Speed (pins height prev)
open NewtonI.Coarse (vector errAt phaseAt)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {u₀ v₀ : t₁.J.verts}

open NewtonI.Speed (Maximal)
variable {Y₁ F₁ : ℝ}

lemma gap_loss {N Y F w D d U : ℝ} (one : 1 ≤ N) (y : 0 < Y)
    (f : 0 ≤ F) (wn : 0 ≤ w) (dn : 0 ≤ D) (b : Y*F ≤ N^(3*lam bg))
    (gap : Y⁻¹ ≤ F*D*w) (low : w ≤ N^d) (small : d ≤ 2*lam bg)
    (hi : N^(-(1/2:ℝ)+mu₁/2) ≤ U) :
    N^(-(1/2:ℝ)+3*d) ≤ U*D := by
  have n := zero_lt_one.trans_le one
  have k : 1 ≤ N^(3*lam bg+d)*D := calc
    _ ≤ F*D*w*Y := (inv_le_iff_one_le_mul₀ y).mp gap
    _ = (Y*F*w)*D := by ring
    _ ≤ _ := by
      rw [Real.rpow_add n]
      exact mul_le_mul_of_nonneg_right (mul_le_mul b low wn (by positivity)) dn
  refine le_trans (le_mul_of_one_le_right (Real.rpow_nonneg n.le _) k) ?_
  rw [← mul_assoc,←Real.rpow_add n]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one
    (by linarith only [small,lam_room bg,mu₁_pos])).trans hi) dn

lemma billable [Short B] (a : Aligned P tm B L z₀) (h : Narrow P bg)
    (us : Stop.Usable P ch C₀ C) (s : P.Stopped) (r : P.traceSize) (l : P.light)
    (stop : Halt P bg (subgraph t₁))
    (play : Playback P bg (decode t₁) t₁.q.order.moves)
    (peak : Maximal P (subgraph t₁) M) (mm : seedEta bg ≤ M)
    (hi : insideCost t₁.q t₁.J = 0 ∨ mu₁ ≤ M)
    (y : 0 < Y₁) (f : 0 ≤ F₁) (b : Y₁*F₁ ≤ P.N^(3*lam bg))
    (found : Found P t₁ Y₁ F₁ t₀) (eq : project t₁.q t₀ = observedTimes z₀.1) :
    Billable P (seat tm) B L (standby bg A.b+bg.M) F₁ Y₁
      (tolerance P.N M (seedTau bg)) (closeFee bg A.b) t₀ z₀ := by
  obtain ⟨w,g,gap⟩ := found
  have tame := accurate a h s r l stop peak mm hi
  have tp := (risk P.one ((seedEta_pos bg).le.trans mm) (seedTau_pos bg).le).pos P.nn
  have sp := price_one bg A.b
  refine ⟨w,g,Speed.weight_cap us _ g.mem,gap,compact tame ?_,?_⟩
  · rw [a.matchA.2.2.2.1]
    exact add_le_add_left (mul_le_of_le_one_right (by linarith only [sp]) (min_le_left ..)) _
  have room : BridgeRoom P t₁ w (standby bg A.b * tolerance P.N M (seedTau bg) *
      spread t₁ t₀ w) := by
    intro p low
    have v := hi.resolve_left p.ne'
    have dn : 0 ≤ spread t₁ t₀ w := width_nn ..
    rw [mul_assoc]
    exact mul_le_mul sp (gap_loss P.one y f (P.event_pos _).le dn b gap low
      (rate_band bg t₁.cut).2 (risk_large P.one v (seedTau_pos bg).le))
      (Real.rpow_nonneg P.nn.le _) (by linarith only [sp])
  exact relative a play g eq (mul_nonneg (by linarith only [sp]) tp.le) tame room
    (by rw [closeFee,mul_assoc])


end
end NewtonI.Spread


import CoulombR3.Section3.SpeedRealReturn
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

variable (num : LocalNumbers r θ η)
    (st : Retry r B A b₀ η k hn hc I₀ (a.J.map H.hom) e f)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (cut : a.cut = none) {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
    (life : (Seat.zero a).Lives B U bM d Z A k (b+1) hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)
    (check : Checked B A d P a.q (project a.q t₀))

def retryPower (r : Coordinates.Range) := r.p.a+debt r-(1-3*r.p.sigma)
def retryGain (r : Coordinates.Range) := 13*r.p.nu*r.g-roughD0
def retryBase (r : Coordinates.Range) (B : ExtendedBackground) (C A : ℝ) (l : ℕ) :=
  regionFee r B C A l + returnFee r B C A l
lemma retry_fin (r : Coordinates.Range) (B : ExtendedBackground) (C A : ℝ) (l : ℕ) :
    retryBase r B C A l ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨regionFee_fin r B C A l,return_fin r B C A l⟩

def double (a : Route r H) (B : ExtendedBackground) (C : ℝ) (L : RoughSpatialField) : Bill a :=
  ⟨power n (retryPower r),(Seat.zero a).region B C L ∪ againSet (Seat.zero a) B C L,
    (Seat.zero a).region_meas.union again_set_m⟩

include num in
lemma retry_margin (h : Specification.Room r ε θ) :
    retryPower r + retryGain r < goal r θ := by
  have s := num.financial
  have c := h.check
  have v := r.p.hlam_lt
  rw [roughD0_eq] at c
  unfold retryPower retryGain goal
  rw [roughD0_eq]
  unfold LocalTestParams.sigma
  rw [r.p.a_eq] at s ⊢
  norm_num at v
  linarith [r.p.hnu_pos,num.pos]

include run st in
lemma double_bound (stp : step n ≤ lag n) :
    (Seat.zero a).pins B U A (double a B C data.field).set ≤
      retryBase r B C A (limit r k η) * ENNReal.ofReal (Real.log n)^3 * power n (retryGain r) := by
  have s : Fintype.card a.J.verts ≤ limit r k η := Route.inside_size st.grown.done.2.2.2.2.1
  have log : 1 ≤ ENNReal.ofReal (Real.log n)^3 := one_le_pow₀ (ENNReal.one_le_ofReal.mpr
    (one_lt_log_of_three_le run.panel.size).le)
  rw [retryBase,add_mul,add_mul]
  refine (measure_union_le _ _).trans (add_le_add
    (((Seat.zero a).localrough run.panel run.law s).trans
      (mul_le_mul' (le_mul_of_one_le_right' log) le_rfl))
    ((repeat_charge run.panel stp s).trans (mul_le_mul' le_rfl (power_le run.ready.setup.prices.one ?_))))
  unfold retryGain;rw [roughD0_eq];linarith

def EnoughR (r : Coordinates.Range) (B : ExtendedBackground) (C A θ : ℝ) (l n : ℕ) :=
  retryBase r B C A l * ENNReal.ofReal (Real.log n)^3 * power n (retryPower r + retryGain r) ≤
    power n (goal r θ)

include run st cut in
lemma double_cost (stp : step n ≤ lag n) (en : EnoughR r B C A θ (limit r k η) n) :
    ((double a B C data.field).test (Seat.zero a)).Costs B U A θ := by
  apply Bill.cheap
  refine (mul_le_mul' le_rfl (double_bound run st stp)).trans ?_
  refine le_trans ?_ (en.trans (goal_le run.ready.setup.prices.one cut))
  rw [mul_left_comm,power_plus run.panel.positive]; exact le_rfl

include st vc cut in
lemma retry_price (ap : 0 < A) :
    ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤
      (double a B C L).price := by
  refine ENNReal.ofReal_le_ofReal (one_edge vc ap ?_ st.pair st.peak st.bill)
  rw [top_coarse cut,Restoration.top]
  linarith [r.p.hnu_lt,r.hz,r.hu',(high_sigma r.p).1]

end
end CoulombR3.Section3.VelocityTest

import CoulombR3.Section3.JoinedMild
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

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ}


open Residence
namespace Paper

variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : LocalEdge P}
  {T : Set (Pins.Times n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}

open CoreGraph
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}


variable (rk : 2 ≤ graphNullity (a.J.map H.hom).coe)

variable {I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {a₁ b₁ : ℝ}
    {apex : Option (LocalEdge P)} {M₁ : ℝ}
    {L₁ : Level n (Paper.limit r B) μ C}
    {Y₂ : a.J.verts → ℝ → PhasePoint} {G₁ : SimpleGraph a.J.verts}
    {S₁ : Finset a.J.verts} {h : Mount a}
    {j₁ : Core a.q a.J}
    (occ : Occurrence r B A b₀ η a₁ b₁ k hn hc I₀ (a.J.map H.hom) S₀)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

variable (env : Setting a B U A ε D₀ Z b₀ μ C k hn hc apex)
    (ch : Channels a w₂)
    {s₂ : Slots G₁ (I ⊕ Fin 2)}
    {p₂ : I → RoughPin}
    {Y₃ : a.J.verts → ℝ → PhasePoint}

variable {y₁ : Input h.slot} {mode : Bool} {Q₀ : ℝ}
    (wt : h.Witness B U L bM l P mode (record a (project a.q t₀) z₂).1 y₁)
    (att : h.Attached e)
    (only : Only B A hn hc (a.J.map H.hom) e)
    (num : Numbers r θ η)
    (panel : Panel r B U bM ε d Z D₀ A M₁ k b n data)

attribute [local instance high] leftType

variable (cell : Margin r B U bM θ l n)
    (ok : VelocityTest.Scale r B A P) (card : Fintype.card a.J.verts ≤ l)
    (cl : clear a) (small : SmallEdges B A mu₀ hn hc (a.J.map H.hom))
    (base₀ : Setting a B U A ε D₀ Z b₀ mu₀ C k hn hc none)
    (base₁ : Setting a B U A ε D₀ Z b₀ mu₁ C k hn hc (some e))
    {low : Level n (Paper.limit r B) mu₀ C}
    {high : Level n (Paper.limit r B) mu₁ C}

variable (lf : C*(n:ℝ)^(1/3:ℝ) ≤ low.fixed)
  (hf : C/Q ≤ high.fixed) (qp : 0 < Q) (up : e.initialScale ≤ Q) (dw : Q ≤ 2*e.initialScale)
  (rule : high.direct = true → FirstRange B A e)
  {gap : ℝ}

variable (wit : h.Witness B U data.field bM l P mode (record a (project a.q t₀) z₂).1 y₁)

variable {req : Pins.Request n} {price : ℝ≥0∞}
    (cap : ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤ price)
    (run₁ : Equipped r B U bM ε d Z D₀ A b₀ η θ M₁ k b n K data)
    (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed) (li : Licensed r U P B A)
    (fund : Frame.Funds r B U bM l n) (bm : 0 ≤ bM)

variable (pd : 0 < gap) (law : UniformFees r B U A n)
    (sq : (n:ℝ)^(-(1/3:ℝ)) ≤ Q)

variable (pn : 1 ≤ (n:ℝ)) (ap : 0 < A) (cp : 0 ≤ C)
    (ul : a₁ ≤ r.α)
    (fl : low.fixed = C*(n:ℝ)^(1/3:ℝ)) (fh : high.fixed = C/Q)

variable (toll₀ : smallLow r B data.field A C l n ≤ power n θ)
    (toll₁ : smallHigh r B U bM A C l n ≤ power n θ)
    (et : 0 < η)
    (pb : lim r.g k η ≤ b)

lemma lag_pos (p : 1 ≤ (n:ℝ)) (fp : 1 ≤ trials r) (a₁ : ℝ) : 0 < lagCut r a₁ n :=
  div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le p) _) (zero_lt_one.trans_le fp)

include num card s₀ ul toll₀ fl in
lemma cost_low (fp : 1 ≤ trials r) :
    (askLow a low U A data.field l (lagCut r a₁ n) (power n (Specification.debt r))).Costs
      B U A θ := by
  refine (lemma_3_26_twoint_low s₀ card (lag_pos s₀.one fp a₁) data).trans ?_
  rw [actual_low fl]
  refine (mul_le_mul' toll₀ le_rfl).trans ?_
  rw [←power_plus (zero_lt_one.trans_le s₀.one)]
  apply power_le s₀.one
  unfold Route.targetPower
  have e := num.paid a ul
  have t := num.funds.1
  unfold mu₁ at e t
  unfold mu₀
  linarith [num.pos]

include num card s₀ ch bm sq law toll₁ fh qp in
lemma cost_high (h : Mount a) (data : RoughFieldData B.Tbar B.T) :
    (askHigh h ch high U A bM Q data.field l (power n (credit r high.direct))).Costs
      B U A θ := by
  refine (lemma_3_26_twoint_high s₀ ch card bm law sq h data).trans ?_
  rw [actual_high qp fh]
  refine (mul_le_mul' toll₁ le_rfl).trans ?_
  rw [←power_plus (zero_lt_one.trans_le s₀.one)]
  apply power_le s₀.one
  unfold Route.targetPower
  have hr : 0 ≤ r.α := by linarith [r.hα,r.ha]
  have e := num.paid a hr
  have t := num.funds.1
  have u := Anchor.nu num
  have l : Mount.loss r h.mark ≤ 60*r.p.nu := by
    unfold Mount.loss
    split <;> linarith [r.p.hnu_pos]
  unfold mu₁ at e t u ⊢
  unfold mu₀
  linarith [num.pos]

include vc ap occ in
lemma paid_low :
    ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤
      power n (Specification.debt r) := by
  have t := earned vc ap (F:=∅) (x:=0) (Finset.empty_subset _) (by simp) occ.loss
  rw [sub_zero] at t
  exact ENNReal.ofReal_le_ofReal t

include vc num ap occ only pn in
lemma paid_high (second : high.direct = false → ¬ FirstRange B A e) :
    ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤
      power n (credit r high.direct) := by
  have t : coarse r H a.mode < mu₀ + premium high.direct := by
    unfold premium
    split <;> linarith [num.high a,Anchor.scales_lt,num.pos]
  have q : (n:ℝ)^(mu₀ + premium high.direct) ≤ Section3.total B A (labels hn hc) (name e) := by
    rw [name_cost]
    cases h : high.direct with
    | true => simpa [premium] using only.peak
    | false =>
      have d := lt_of_not_ge (second h)
      rw [(physical vc.1.phys.first).size] at d
      refine (Real.rpow_le_rpow_of_exponent_le pn ?_).trans d.le
      norm_num [mu₀,iota₀,premium]
  unfold credit
  rw [sub_sub]
  exact ENNReal.ofReal_le_ofReal (one_edge vc ap t only.mem q occ.loss)

end Paper

end
end CoulombR3.Section3.TwoChords

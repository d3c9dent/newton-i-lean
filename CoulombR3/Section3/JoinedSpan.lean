import CoulombR3.Section3.JoinedBill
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

def lagCut (r : Coordinates.Range) (a₁ : ℝ) (n : ℕ) :=
  (n:ℝ)^(-mu₀-2*a₁) / trials r

include occ in
lemma trials_one : 1 ≤ trials r := by
  have g : 1 ≤ r.g := Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt occ.grown.small)
  unfold trials; linarith [show 1 ≤ (r.g:ℝ) by exact_mod_cast g]

include rk small in
lemma span_choice (u : 1 ≤ trials r)
    (hit : Found a B A a₁ (trials r) hn hc t₀) :
    ∃ w : LegalPair a, lagCut r a₁ n ≤ spread a t₀ (w.val 0) := by
  obtain ⟨p,m,d⟩ := hit
  obtain ⟨w,c,h⟩ := choose_second rk m
  refine ⟨⟨w,c⟩,?_⟩
  change _ ≤ spread a t₀ (w 0)
  rw [h,lagCut,div_le_iff₀ (by linarith)]
  have mp := small (side a p) (show (a.J.map H.hom).Adj (code a p.1) (code a p.2)
    from ⟨_,_,m.1,rfl,rfl⟩)
  have hd : 0 ≤ spread a t₀ p := width_nn ..
  have r₁ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have wp := Real.rpow_pos_of_pos r₁ mu₀
  apply le_of_mul_le_mul_right _ wp
  rw [←Real.rpow_add r₁,show -mu₀-2*a₁+mu₀ = -(2*a₁) by ring,Real.rpow_neg r₁.le,mul_comm _ (trials r)]
  exact d.trans (mul_le_mul_of_nonneg_left mp (mul_nonneg (by linarith) hd))

include base₀ rk small occ num ok card cl cell run₁ legal cap lf in
theorem capture_low
    (hit : ∀ t ∈ a.useTimes B U A d bM Z k b hn hc req, Found a B A a₁ (trials r) hn hc t) :
    (askLow a low U A data.field l (lagCut r a₁ n) price).Captures B U bM d Z A k b hn hc 1 := by
  have v := base₀.compat
  have tab := run₁.ready.tables.tab P v.1.phys
  refine ⟨req,legal,Seat.unchanged ?_ ?_ ?_⟩
  · exact Pins.eligible_meas tab _ _ legal.2.2
  · exact fun t m => Seat.original v (legal.sub m) (Nat.le_succ b)
  intro t u z rel
  rw [weight_id base₀.sample.pay v.1] at cap
  unfold rawCost
  refine mul_le_mul' ((mul_le_of_le_one_right' (min_le_right ..)).trans cap) ?_
  let T := a.useTimes B U A d bM Z k b hn hc req
  let Y (w : LegalPair a) := {q | q ∈ T ∧ lagCut r a₁ n ≤ spread a q (w.val 0)}
  have q := Seat.original v (legal.sub u) (Nat.le_succ b)
  refine (split_omitted (Y:=Y) ?_).trans (Finset.sum_le_sum ?_)
  · intro t' t₁ _
    obtain ⟨w,h⟩ := span_choice rk small (trials_one occ) (hit _ t₁)
    exact ⟨w,t₁,h⟩
  intro w _
  exact low_receipt occ q rel w.property num run₁.panel cell ok card cl small base₀ lf
    (fun _ m _ => ⟨Seat.original v (legal.sub m.1) (Nat.le_succ b),m.2⟩)

end Paper

end
end CoulombR3.Section3.TwoChords

import CoulombR3.Section3.JoinedCosts
import CoulombR3.Section3.NearTheorem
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

variable (r₀ : Residence.Control r B U A (Paper.limit r B) mu₀ C n)
    (r₁ : Residence.Control r B U A (Paper.limit r B) mu₁ C n)
    (na : ¬ NearAngle.Raised B U A (a.J.map H.hom) e)

include only num occ vc s₀ r₁ na in
lemma hinge : Hinge B U e := by
  have p := s₀.one
  have pn := zero_lt_one.trans_le p
  have sz := (physical vc.1.phys.first).size
  refine ⟨?_,?_⟩
  · have y := boundary_high occ.grown (upper_eta num).le only sz
    have m : (a.J.map H.hom).Adj e.left e.right := only.mem
    have z := And.intro ((a.J.map H.hom).edge_vert m) ((a.J.map H.hom).edge_vert m.symm)
    apply r₁.room.small P vc.1.phys e
    intro f adj
    have w := y f (touch_adj z adj) (fun u => adj.1 (Option.some.inj u.symm))
    unfold Residence.ordinary at w
    rw [sz] at w ⊢
    refine w.trans ?_
    have lo := (NearAngle.locate_scale p vc.1.phys e).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) lo 2) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [←Real.rpow_mul_natCast pn.le,←Real.rpow_add pn]
    exact Real.rpow_le_rpow_of_exponent_le p (by norm_num [mu₁,iota₀])
  · rw [sz]
    exact le_of_not_gt fun u => na ⟨only.mem,only.peak,u.le⟩

include only num occ vc s₀ bd r₁ na et in
lemma prepare_high : Setting a B U A ε D₀ Z b₀ mu₁ C k hn hc (some e) := by
  refine setting vc s₀ bd occ r₁ et (upper_eta num).le ?_ ?_
  · intro j m ne
    exact only.next _ m (by rintro rfl;exact ne (by rw [name,labels_inverse]))
  · intro g eg
    have eq := Option.some.inj eg
    subst g
    exact ⟨rfl,hinge vc s₀ occ only num r₁ na⟩

include small num occ vc s₀ bd r₀ et in
lemma prepare_low : Setting a B U A ε D₀ Z b₀ mu₀ C k hn hc none :=
  setting vc s₀ bd occ r₀ et ((upper_eta num).trans scales_lt).le
    (fun j m _ => small j m) (by simp)

include s₀ bd occ ch att only num cell ok card run₁ li fund bm qp up dw rule
  fh toll₁ et r₁ na vc pb in
lemma settled (second : high.direct = false → ¬ FirstRange B A e) :
    let t := askHigh h ch high U A bM Q data.field l (power n (credit r high.direct))
    t.Costs B U A θ ∧ t.Captures B U bM d Z A k b hn hc 1 := by
  have sq := (NearAngle.locate_scale s₀.one vc.1.phys e).1.trans up
  have leg := NearAngle.legal vc pb (run₁.ready.tables.tab P vc.1.phys) occ.grown
  have y := prepare_high vc s₀ bd occ only num et r₁ na
  have z := paid_high vc occ only num s₀.one run₁.panel.pos second
  exact ⟨cost_high s₀ ch num card qp bm run₁.panel.law sq fh toll₁ h data,
    capture_high occ ch att only num cell ok card y fh.ge qp up dw rule z run₁
      leg (NearAngle.given only.mem) li fund bm⟩

end Paper

end
end CoulombR3.Section3.TwoChords

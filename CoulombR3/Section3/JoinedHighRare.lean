import CoulombR3.Section3.JoinedLowRare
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

variable (ix : Indices r b₀ θ k i j)
    (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (clock : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ M₁ k b n K data)

variable (unit : Residence.Control r B U A (Paper.limit r B) mu₁ (uniformC r B U) n)

def highEvent (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A b₀ η : ℝ) (k i j : ℕ) (mode : Bool) : Mark :=
  fun {_} {P} hn hc => ∃ I Y S, ∃ e : LocalEdge P,
    Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I Y S ∧
    2 ≤ graphNullity Y.coe ∧ Only B A hn hc Y e ∧ ¬ NearAngle.Raised B U A Y e ∧
    (mode = true ↔ FirstRange B A e)

def table (unit : Residence.Control r B U A (Paper.limit r B) mu₁ (uniformC r B U) n)
    (mode : Bool) (p : 1 ≤ (n:ℝ)) (Q : ℝ) :=
  levelFor unit mode (max 1 (uniformC r B U/Q)) p (le_max_left ..)

def candidate (a : Route r H) (unit : Residence.Control r B U A (Paper.limit r B) mu₁ (uniformC r B U) n)
    (mode : Bool) (p : 1 ≤ (n:ℝ)) (bM : ℝ) (L : RoughSpatialField) (s : NearAngle.Slot l n) :
    Specification.Test a :=
  if ok : ∃ h, NearAngle.Matches a s.1 h then
    if edges : ∃ w, Channels a w then
      askHigh ok.choose edges.choose_spec (table unit mode p (2*bin n s.2)) U A bM
        (2*bin n s.2) L l (power n (credit r mode))
    else ⟨Seat.zero a,fun _ => 0,measurable_const⟩
  else ⟨Seat.zero a,fun _ => 0,measurable_const⟩

def planHigh (unit : Residence.Control r B U A (Paper.limit r B) mu₁ (uniformC r B U) n)
    (mode : Bool) (p : 1 ≤ (n:ℝ)) (bM : ℝ) (L : RoughSpatialField) (l : ℕ) :
    VelocityTest.Plan r n (Fintype.card (NearAngle.Slot l n)) :=
  fun {_} a i => candidate a unit mode p bM L ((Fintype.equivFin (NearAngle.Slot l n)).symm i)

include unit pn in
lemma specify (mode : Bool) (bM : ℝ) (L : RoughSpatialField)
    {s : NearAngle.Address l} (i : Bin n) (has : ∃ h, NearAngle.Matches a s h)
    (edges : ∃ w, Channels a w) :
    planHigh unit mode pn bM L l a (Fintype.equivFin (NearAngle.Slot l n) (s,i)) =
    askHigh has.choose edges.choose_spec (table unit mode pn (2*bin n i)) U A bM
      (2*bin n i) L l (power n (credit r mode)) := by
  simp only [planHigh,Equiv.symm_apply_apply,candidate,dite_eq_left has,dite_eq_left edges]

include num et run₁ pb pr li s₀ bd ok unit bm in
lemma admit_high
    (cell : Margin r B U bM θ (VelocityTest.limit r k η) n)
    (fund : Frame.Funds r B U bM (VelocityTest.limit r k η) n)
    (toll : smallHigh r B U bM A (uniformC r B U) (VelocityTest.limit r k η) n ≤ power n θ)
    (event : highEvent r B U A b₀ η k i j mode hn hc) :
    (file (planHigh unit mode s₀.one bM data.field (VelocityTest.limit r k η)) B U A θ).Admits
      B U bM d ε D₀ Z A b₀ η k b hn hc := by
  obtain ⟨I,Y,S,e,hit,rank,u,na,range⟩ := event
  let l := VelocityTest.limit r k η
  obtain ⟨p,idx⟩ := NearAngle.locates (l:=l) (NearAngle.size
    hit.grown.done.2.2.2.1 hit.grown.done.2.2.2.2.1) u.mem
  obtain ⟨lo,t,down,up⟩ := NearAngle.locate_scale s₀.one pr.pref e
  have qp := (Real.rpow_pos_of_pos (zero_lt_one.trans_le s₀.one) _).trans_le (lo.trans up)
  have dw := mul_le_mul_of_nonneg_left down (show (0:ℝ) ≤ 2 by norm_num)
  let v := (Fintype.equivFin (NearAngle.Slot l n)) (p,t)
  refine enroll hit.grown v ?_
  intro H a eq _ vc
  subst Y
  have card : Fintype.card a.J.verts ≤ l := Route.inside_size hit.grown.done.2.2.2.2.1
  have has : ∃ h, NearAngle.Matches a p h := by
    obtain ⟨h,w⟩ := Mount.exists_attached num vc u run₁.panel.pos
    exact ⟨h,(NearAngle.matches_iff idx h).mpr w⟩
  have edges := choose_two rank
  rw [specify s₀.one unit mode bM data.field t has edges]
  let T := table unit mode s₀.one (2*bin n t)
  have fixed : T.fixed = uniformC r B U / (2*bin n t) := by
    have e₁ : e.initialScale ≤ 1 := min_le_left ..
    exact max_eq_right ((le_div_iff₀ qp).mpr (le_trans
      (by linarith : 1*(2*bin n t) ≤ 4) (le_max_left ..)))
  exact settled vc s₀ bd hit edges.choose_spec ((NearAngle.matches_iff idx _).mp has.choose_spec)
    u num cell ok card qp up dw range.mp run₁ li fund bm fixed toll et pb unit na
    (fun f m => Bool.false_ne_true (f.symm.trans (range.mpr m)))

include num et pb clock fk seq in
theorem high_rare (i j : ℕ) (mode : Bool) :
    Stop.Rare r B A D₀ Z M₀ (highEvent r B U A b₀ η k i j mode) := by
  obtain ⟨_,run⟩ := seq.exists
  have ap := run.panel.pos
  have bm := zero_le_one.trans clock.one
  let l := VelocityTest.limit r k η
  let C := uniformC r B U
  refine probability_bound fk run.ready.room (zero_le_one' ℝ) ?_ (seq.mono (fun _ t => t.ready))
  filter_upwards [seq,NearAngle.slots l num.pos,scales r B ap,license clock ap,
    sampled (boundsR B.toVlasovBackground r.β).2 (size_one r B) B.hTbar B.hT ap,
    TreeVolume.bounded r B ap, control_for clock ap mu₁_pos scales_lt.le,
    margin num B U bm l, Frame.funds num B U bm l,high_mild r B U bM C l ap θ num.pos]
    with n run slots sc lic sample bd unit cell fund pay _
  exact file_covers (planHigh unit mode sample.one bM data.field l) slots (fun pr x =>
    admit_high sample bd num (sc _ pr.pref) run (lic _ pr.pref) bm et pb pr unit cell fund pay x)

end Paper

end
end CoulombR3.Section3.TwoChords

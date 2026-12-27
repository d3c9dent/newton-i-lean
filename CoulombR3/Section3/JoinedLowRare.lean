import CoulombR3.Section3.JoinedHinge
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

def lowEvent (r : Coordinates.Range) (B : ExtendedBackground) (A b₀ η : ℝ)
    (k i j : ℕ) : Mark :=
  fun {_} {_} hn hc => ∃ I Y S, Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I Y S ∧
    2 ≤ graphNullity Y.coe ∧ Unmarked r hn hc Y ∧ SmallEdges B A mu₀ hn hc Y

def planLow (low : Level n (Paper.limit r B) mu₀ C) (U : Pins.Calibration)
    (L : RoughSpatialField) (A a₁ : ℝ) (l : ℕ) : VelocityTest.Plan r n 1 :=
  fun a _ => askLow a low U A L l (lagCut r a₁ n) (power n (Specification.debt r))

include num ix et run₁ pb pr li s₀ bd ok r₀ fl in
lemma admit_low
    (cell : Margin r B U bM θ (VelocityTest.limit r k η) n)
    (toll₀ : smallLow r B data.field A C (VelocityTest.limit r k η) n ≤ power n θ)
    (event : lowEvent r B A b₀ η k i j hn hc) :
    (file (planLow low U data.field A (r.lo i j) (VelocityTest.limit r k η)) B U A θ).Admits
      B U bM d ε D₀ Z A b₀ η k b hn hc := by
  obtain ⟨I,Y,S,hit,rank,no,cheap⟩ := event
  have tab := run₁.ready.tables.tab P pr.pref
  obtain ⟨win⟩ := windows tab hn hc hit.cy
  refine enroll_cut hit.cy hit.subset win.left li hit.grown 0 ?_
  intro H a eq sel vc
  subst Y
  have card : Fintype.card a.J.verts ≤ VelocityTest.limit r k η :=
    Route.inside_size hit.grown.done.2.2.2.2.1
  have legal := win.legal tab vc hit.grown pb (exempt vc sel)
  have base := prepare_low vc s₀ bd hit num cheap et r₀
  exact ⟨cost_low s₀ num card ix.al.le fl toll₀ (trials_one hit),
    capture_low rank hit num cell ok card (unmarked_clear vc no) cheap base fl.ge
      (paid_low vc hit run₁.panel.pos) run₁ legal
      (fun _ v => win.finds legal hit.cy hit.subset hit.positive (hit.test _) v)⟩

def uniformC (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) :=
  max 4 (max (Paper.limit r B) (Residence.allowance r B U (Paper.limit r B)))

lemma control_for (clock : r.Clocks B U bM) (ap : 0 < A) (mp : 0 < μ) (ms : μ ≤ mu₀) :
    ∀ᶠ n in atTop, Residence.Control r B U A (Paper.limit r B) μ (uniformC r B U) n :=
  Residence.control clock ap mp ms (limit_one r B (size_one r B))
    ((le_max_right ..).trans (le_max_right ..))

def levelFor (c : Residence.Control r B U A (Paper.limit r B) μ (uniformC r B U) n)
    (direct : Bool) (t : ℝ) (p : 1 ≤ (n:ℝ)) (ht : 1 ≤ t) :
    Level n (Paper.limit r B) μ (uniformC r B U) :=
  ⟨p,limit_one r B (size_one r B),(le_max_left ..).trans (le_max_right ..),le_max_left ..,
    c.cutoffs,direct,t,ht⟩

include num ix et pb clock fk seq in
theorem low_rare :
    Stop.Rare r B A D₀ Z M₀ (lowEvent r B A b₀ η k i j) := by
  obtain ⟨_,run⟩ := seq.exists
  have ap := run.panel.pos
  have bm := zero_le_one.trans clock.one
  let l := VelocityTest.limit r k η
  let C := uniformC r B U
  refine probability_bound fk run.ready.room (zero_le_one' ℝ) ?_ (seq.mono (fun _ t => t.ready))
  filter_upwards [seq,scales r B ap,license clock ap,
    sampled (boundsR B.toVlasovBackground r.β).2 (size_one r B) B.hTbar B.hT ap,
    TreeVolume.bounded r B ap, control_for clock ap (mu₁_pos.trans scales_lt) le_rfl,
    margin num B U bm l, low_mild r B data.field C l ap θ num.pos]
    with n run sc lic sample bd r₀ cell pay _
  have p : ((1:ℕ):ℝ) ≤ (n:ℝ)^θ := by
    rw [Nat.cast_one]; exact Real.one_le_rpow sample.one num.pos.le
  let low := levelFor r₀ false (C * (n:ℝ)^(1/3:ℝ)) sample.one
    (one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 4).trans (le_max_left ..))
      (Real.one_le_rpow sample.one (by norm_num)))
  exact file_covers (planLow low U data.field A (r.lo i j) l) p (fun pr x =>
    admit_low sample bd num (sc _ pr.pref) run (lic _ pr.pref) (low:=low) rfl et pb r₀ ix pr cell pay x)

end Paper

end
end CoulombR3.Section3.TwoChords

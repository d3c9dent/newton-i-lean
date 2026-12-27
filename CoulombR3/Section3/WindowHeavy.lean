import CoulombR3.Section3.WindowVisible
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

variable {u₁ u₂ : Core a.q a.J}
    (el : label a.q u₁.val = name e) (fl' : label a.q u₂.val = name f)
    (root : a.ξ.val.val = e.left)
    (tab : Pins.Timetable P B U r.base A d bM)
    {req : Pins.Request n} (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed)
    (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)
variable (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)
    (level : e.initialScale ≤ Q)

variable (hm : 1 ≤ bM) (bdm : bM*(n:ℝ)^(-3*p.nu+3*p.chi) ≤ band n p)
  (ht : Height r B U A mu₁ n) (est : Tails p U A n)
  (dd : d ≤ p.nu) (eq : r.base.a = p.a)
  (qp : 0 < Q) (qu : Q ≤ 2*e.initialScale)

variable (st : FirstEquality.Stable r B U A n) (sz : Fintype.card a.J.verts ≤ l)

variable (narrow : p.lamStar < mu₁/10^6)
    (double : Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁))
    (cheap : Section3.weight B A f < (n:ℝ)^(-alpha0))
    (cut : removed a = some (name f))

variable (qd : (n:ℝ)^(-(1/3:ℝ)) ≤ Q)
    (q₁ : Quick r B A hn hc a f)

variable (cyc : graphNullity (a.J.map H.hom).coe ≠ 0)
    (dark : ¬ Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁))
    {w₁ : a.J.verts × a.J.verts} (miss : loose a w₁)

variable (weakBridge : Ring a.J (name f) → (n:ℝ)^(-alpha0) ≤ Section3.weight B A f)
    (att : h.Attached e)

variable (u : Only B A hn hc (a.J.map H.hom) e)
  (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
  (bm : 0 ≤ bM) (fund : Frame.Funds r B U bM l n)
  (tg : Pivot.Tight B data.field n) (source : Pivot.Contact r B A n)
  (paid : Pivot.Rates B (Frame.reach B r U) (spacing U bM) (Mount.width r B U) n)
  (m : Modest r B U bM A θ l n)

variable (pp : prepaid A n ≤ power n θ)

include num vc tr hit pair narrow qp qu pp in
lemma heavy_price :
    ENNReal.ofReal (debit B A hn hc a * installment B p s₁ s₂ f) ≤ budget n Q := by
  refine (ask_le tr hit qp qu (charge_general num vc tr hit pair (x:=0) (.inl rfl))).trans (paid_le qp ?_)
  have pn := zero_lt_one.trans_le tr.old
  rw [←ENNReal.ofReal_pow qp.le,ask_eq _ _ pn qp]
  refine (mul_le_mul' pp le_rfl).trans ?_
  rw [←power_plus pn]
  apply power_le tr.old
  have d := num.funds.2.1
  have v := num.funds.2.2
  unfold powerAsk premium LocalTestParams.chi
  norm_num [mu₁] at d v narrow
  linarith [p.hnu_lt,p.hlamStar_lo]

include num et vc run tr hit pair level narrow qp qu qd pp cyc dark weakBridge att pb lic ok sz bm fund tg source paid m in
lemma heavy_claim :
    Valid (bid h B U bM data.field l Q) B U bM d Z A θ k b hn hc
      (installment B p s₁ s₂ f) := by
  have u := singleton hit pair dark
  have tv := run.ready.tables.tab P vc.1.phys
  have leg := NearAngle.legal vc pb tv pair.grown
  obtain ⟨w,miss⟩ := loose_exists cyc
  have seen₀ := visible num et hit pair miss weakBridge h
  have c := Single.visible_chord num vc h att u bm paid tg sz source run lic
    leg (NearAngle.given u.mem) miss seen₀
  refine ⟨h.afford fund bm run.panel.law qd c.2.1 c.1 (saves num h paid.pn qp m),
    _,leg,Seat.unchanged (Pins.eligible_meas tv _ _ leg.2.2)
      (fun _ s => Seat.original vc (leg.sub s) (Nat.le_succ b)) ?_⟩
  intro t s z rel
  have q := Seat.original vc (leg.sub s) (Nat.le_succ b)
  have y := h.major num vc pair.grown run.panel q rel att u tv lic ok fund bm sz
    (fun _ => Mount.booked num vc u tv lic leg (NearAngle.given u.mem) s)
    level c.1 (c.2.2 t s z rel)
  have cap := heavy_price num vc tr hit pair qp qu narrow pp
  exact (fixed vc tr _ (installment_nn ..) _).trans (cap.trans (le_mul_of_one_le_right' y))

end
end CoulombR3.Section3.WindowTest

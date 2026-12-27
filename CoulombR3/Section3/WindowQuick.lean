import CoulombR3.Section3.WindowDiscount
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

variable (fq : quickFactor r B U A l n ≤ power n θ)

include num st sz narrow qp qd fq in
lemma quick_cost (u : Core a.q a.J) :
    ((quickBill a B U p A Q u).test (Seat.zero a)).Costs B U A θ := by
  apply Bill.cheap
  have h : (quickBill a B U p A Q u).price = ask r p n A Q alpha0 := by
    unfold quickBill;split <;> rfl
  unfold Bill.Affordable
  rw [h]
  refine (mul_le_mul' le_rfl (quick_area qp st sz qd u p)).trans ?_
  have pn := zero_lt_one.trans_le st.one
  rw [←mul_assoc,←mul_assoc,ask_eq _ _ pn qp]
  calc
    _ = quickFactor r B U A l n * power n (powerAsk r p alpha0) * power n (15*r.p.nu) := by
      unfold quickFactor;ac_rfl
    _ ≤ _ := (mul_le_mul' (mul_le_mul' fq le_rfl) le_rfl).trans (by
        rw [←power_plus pn,←power_plus pn]
        exact power_le st.one (quick_gap num narrow a))

include num vc panel hit el level in
lemma quick_mem (live : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rp : (Seat.zero a).RelationAt P (project a.q t₀) z₂) :
    record a (project a.q t₀) z₂ ∈ (quickBill a B U p A Q u₁).set := by
  have base : record a (project a.q t₀) z₂ ∈ phaseBall (sizeR r B) _ := by
    change z₂.2 ∈ Metric.closedBall 0 (sizeR r B)
    simpa [Metric.mem_closedBall,dist_zero_right] using root_bounded live vc rp panel
  unfold quickBill;split
  next c =>
    exact ⟨base,true_velocity vc hit el panel live rp level (main_forest num vc hit el panel live)
      (fun q => False.elim (c _ ((live.realizes vc).pair_tag _ q)))⟩
  exact base

def selectQuick (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (p : LocalTestParams) (A Q : ℝ) (e₀ : Sym2 (Fin n)) : Test a :=
  if h : ∃ u : Core a.q a.J, label a.q u.val = e₀ then
    (quickBill a B U p A Q h.choose).test (Seat.zero a)
  else ⟨Seat.zero a,fun _ => 0,measurable_const⟩

include num vc run tr hit pair level st sz narrow qp qu qd fq q₁ in
lemma quick_claim :
    Valid (selectQuick a B U p A Q (name e)) B U bM d Z A θ k b hn hc
      (installment B p s₁ s₂ f) := by
  have t := main_core num vc hit pair tr.pos
  rw [selectQuick,dite_eq_left t]
  refine ⟨quick_cost num qp st sz narrow qd fq _,a.free,vc.free_ok b,Seat.unchanged
    (Pins.eligible_meas (run.ready.tables.tab _ vc.1.phys) _ _ (vc.free_ok b).2.2)
    (fun _ m => Seat.original vc m (Nat.le_succ b)) ?_⟩
  intro y u z rp
  have v := quick_mem num vc hit t.choose_spec run.panel level (Seat.original vc u (Nat.le_succ b)) rp
  refine (fixed vc tr _ (installment_nn ..) _).trans ((ask_le tr hit qp qu
    (charge_quick num vc tr hit pair q₁)).trans ?_)
  let b₁ := quickBill a B U p A Q t.choose
  refine le_trans ?_ (Set.indicator_of_mem v (fun _ => b₁.price)).symm.le
  unfold b₁ quickBill;split <;> exact le_rfl

end
end CoulombR3.Section3.WindowTest

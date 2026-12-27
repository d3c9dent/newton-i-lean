import CoulombR3.Section3.WindowAssess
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

lemma installment_nn (B : ExtendedBackground) (p : LocalTestParams) (s₁ s₂ : ℝ)
    (f : LocalEdge P) : 0 ≤ installment B p s₁ s₂ f :=
  mul_nonneg (by positivity) measureReal_nonneg

include vc tr in
lemma fixed (T : Set (Pins.Times n)) {x : ℝ} (_xp : 0 ≤ x) (v : TreeVolume.Times a.q) :
    rawCost a.q a.J B A hn hc T (ENNReal.ofReal x) v ≤
      ENNReal.ofReal (debit B A hn hc a * x) := by
  have h := prob vc tr.pos
  rw [rawCost,←weight_id tr.pos vc.1,ENNReal.ofReal_mul (debit_nn (hn:=hn) (hc:=hc) tr a)]
  exact (mul_le_of_le_one_right' (show omittedIntegral a.q (clocks B A hn hc) T v ≤ 1 from
    prob_le_one (μ:=probabilities a.q (clocks B A hn hc)))).trans
    (mul_le_mul' le_rfl (min_le_left ..))

include tr et hit pair rk qp qu in
lemma fee_le {x : ℝ} (xp : 0 ≤ x)
    (cost : (f.dStar B.Tbar).real (slice s₁ s₂) ≤ x*Section3.weight B A f) :
    debit B A hn hc a * installment B p s₁ s₂ f ≤ tariffQ n p Q * x := by
  have pos := debit_nn (hn:=hn) (hc:=hc) tr a
  change debit B A hn hc a * (coeff p n * _) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost
    (show 0 ≤ coeff p n by unfold coeff; positivity)) pos) ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (scaled et tr hit pair rk qp qu) xp)

include vc et tr hit pair rk el fl' root tab legal given run level hm bdm ht est dd eq qp qu in
lemma regular_charge (lg : P.N^(-p.a/2) < (f.dStar B.Tbar).real univ) :
    (ticket B U p A Q u₁ u₂).Captures B U bM d Z A k b hn hc
      (ENNReal.ofReal (installment B p s₁ s₂ f)) := by
  refine ⟨req,legal,Seat.unchanged (Pins.eligible_meas tab _ _ legal.2.2)
    (fun _ t => Seat.ordinary vc (legal.sub t) (Nat.le_succ b)
      (sit vc rk el root legal t).2.2.2.1 (fits rk el root _)) ?_⟩
  intro t m z h
  have live := Seat.ordinary vc (legal.sub m) (Nat.le_succ b)
      (sit vc rk el root legal m).2.2.2.1 (fits rk el root _)
  have cent := central vc hit tab legal given m pair.first
  have ok := accepted legal m pair.next
  have f₀ := keep_time tr hit tab est ht vc.1.phys dd lg ok eq pair.adj hm bdm cent
  refine (fixed vc tr _ (installment_nn ..) _).trans (le_trans ?_
    (bill_min vc hit rk el fl' run.panel level live h))
  apply ENNReal.ofReal_le_ofReal
  refine fee_le et tr hit pair rk qp qu ?_ f₀
  have la := Real.log_nonneg tr.old
  have bp := band_pos (zero_lt_one.trans_le tr.old) p
  have ap := tr.pos
  split_ifs <;> positivity

end
end CoulombR3.Section3.WindowTest

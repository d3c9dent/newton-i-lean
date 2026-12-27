import CoulombR3.Section3.WindowWeighted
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

variable (narrow : p.lamStar < mu₁/10^6)
    (double : Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁))
    (cheap : Section3.weight B A f < (n:ℝ)^(-alpha0))
    (cut : removed a = some (name f))

variable (qd : (n:ℝ)^(-(1/3:ℝ)) ≤ Q)
    (q₁ : Quick r B A hn hc a f)

def ask (r : Coordinates.Range) (p : LocalTestParams) (n : ℕ) (A Q x : ℝ) :=
  ENNReal.ofReal (tariffQ n p Q * (A*Real.log n) * (n:ℝ)^(premium r p-x))

def powerAsk (r : Coordinates.Range) (p : LocalTestParams) (x : ℝ) :=
  (-1+14*p.chi)+(premium r p-x)

def prepaid (A : ℝ) (n : ℕ) := ENNReal.ofReal 8 * ENNReal.ofReal (A*Real.log n)

lemma prepaid_mild (ap : 0 < A) : Mild (prepaid A) :=
  (Mild.real 8).mul ((Mild.real A).times Mild.log (Eventually.of_forall fun _ => ap.le))

lemma ask_eq (r : Coordinates.Range) (p : LocalTestParams) (pn : 0 < (n:ℝ)) (qp : 0 < Q) (A x : ℝ) :
    ask r p n A Q x * ENNReal.ofReal (Q^2) =
    prepaid A n * power n (powerAsk r p x) := by
  rw [ask,ENNReal.ofReal_mul' (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ENNReal.ofReal_mul (quote_nn ..),powerAsk,power_plus pn,prepaid]
  calc
    _ = ENNReal.ofReal (tariffQ n p Q) * ENNReal.ofReal (Q^2) *
        ENNReal.ofReal (A*Real.log n) * power n (premium r p-x) := by unfold FirstEquality.power;ac_rfl
    _ = _ := by rw [price_eq n p qp];ac_rfl

include tr hit qp qu in
lemma ask_le (w : debit B A hn hc a * Section3.weight B A f ≤
      (n:ℝ)^(premium r p-x) * (Section3.weight B A e)⁻¹) :
    ENNReal.ofReal (debit B A hn hc a * installment B p s₁ s₂ f) ≤ ask r p n A Q x := by
  have pos := debit_nn (hn:=hn) (hc:=hc) tr a
  have z := mul_nonneg tr.pos.le (Real.log_nonneg tr.old)
  have c : 0 ≤ coeff p n := by unfold coeff;positivity
  apply ENNReal.ofReal_le_ofReal
  change debit B A hn hc a * (coeff p n * _) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (D_total tr f _) c) pos) ?_
  calc
    _ = coeff p n * (A*Real.log n) * (debit B A hn hc a * Section3.weight B A f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left w (mul_nonneg c z)
    _ = coeff p n * (Section3.weight B A e)⁻¹ * (A*Real.log n) * (n:ℝ)^(premium r p-x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (unweight hit (zero_lt_one.trans_le tr.old) qp qu) z) (by positivity)

end
end CoulombR3.Section3.WindowTest

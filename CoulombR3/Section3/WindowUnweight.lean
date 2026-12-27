import CoulombR3.Section3.WindowReprice
import CoulombR3.Section3.WindowVelocity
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

def tariffQ (n : ℕ) (p : LocalTestParams) (Q : ℝ) :=
  8 * (n:ℝ)^(-1+14*p.chi) / Q^2

def coeff (p : LocalTestParams) (n : ℕ) := 2 * (n:ℝ)^(10*p.chi)

def debit (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (a : Route r H) := inverseTree a.q a.J (Section3.total B A (labels hn hc))

include tr in
lemma debit_nn (a : Route r H) : 0 ≤ debit B A hn hc a := by
  unfold debit inverseTree
  exact Finset.prod_nonneg fun i _ => inv_nonneg.mpr (tr.total_nonneg _ _)

lemma quote_nn (n : ℕ) (p : LocalTestParams) (Q : ℝ) : 0 ≤ tariffQ n p Q := by
  unfold tariffQ; positivity

include hit in
lemma unweight (pn : 0 < (n:ℝ)) (qp : 0 < Q) (qu : Q ≤ 2*e.initialScale) :
    coeff p n * (Section3.weight B A e)⁻¹ ≤ tariffQ n p Q := by
  have ep := (Real.rpow_pos_of_pos pn _).trans_le hit.big
  rw [tariffQ,←div_eq_mul_inv,div_le_div_iff₀ ep (by positivity)]
  have lt : Q^2 ≤ 4*e.initialScale^2 := by nlinarith [pow_le_pow_left₀ qp.le qu 2]
  apply le_trans (mul_le_mul_of_nonneg_left lt (show 0 ≤ coeff p n by unfold coeff;positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left hit.high (by positivity))
  rw [←mul_assoc _ _ (e.initialScale^2),←mul_assoc _ _ (e.initialScale^2),mul_assoc (8:ℝ),
    ←Real.rpow_add pn,show -1+14*p.chi+(1-4*p.chi) = 10*p.chi by ring]
  unfold coeff
  exact le_of_eq (by ring)

include tr hit et pair rk in
lemma scaled (qp : 0 < Q) (qu : Q ≤ 2*e.initialScale) :
    coeff p n * debit B A hn hc a * Section3.weight B A f ≤ tariffQ n p Q := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (tree_price et hit pair rk)
    (show 0 ≤ coeff p n by unfold coeff;positivity)).trans
    (unweight hit (zero_lt_one.trans_le tr.old) qp qu)

def insideWindow (B : ExtendedBackground) (f : LocalEdge P) (s₁ s₂ : ℝ) :=
  slice s₁ s₂ ∩ Pins.domain B f
lemma inside_m : MeasurableSet (insideWindow B f s₁ s₂) :=
  (measurableSet_Icc.inter measurableSet_Ioi).inter measurableSet_Icc

include tab tr in
lemma D_inside (f : LocalEdge P) (s₁ s₂ : ℝ) :
    (f.dStar B.Tbar).real (slice s₁ s₂) ≤
      A * Real.log n * (Pins.lawOf B A f).real (insideWindow B f s₁ s₂) := by
  have fin := (tab.law f).finite
  have sub : slice s₁ s₂ ⊆ insideWindow B f s₁ s₂ ∪ (Pins.domain B f)ᶜ :=
    fun x m => (em (x ∈ Pins.domain B f)).imp (fun h => ⟨m,h⟩) id
  have b := (measureReal_mono (μ:=Pins.lawOf B A f) sub).trans (measureReal_union_le _ _)
  rw [Pins.domain_full (tab.law f),add_zero] at b
  exact (D_bound tr f _).trans (mul_le_mul_of_nonneg_left b
    (mul_nonneg tr.pos.le (Real.log_nonneg tr.old)))

end
end CoulombR3.Section3.WindowTest

import CoulombR3.Section3.WindowPins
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

variable (st : FirstEquality.Stable r B U A n) (sz : Fintype.card a.J.verts ≤ l)

variable (hm : 1 ≤ bM) (bdm : bM*(n:ℝ)^(-3*p.nu+3*p.chi) ≤ band n p)
  (ht : Height r B U A mu₁ n) (est : Tails p U A n)
  (dd : d ≤ p.nu) (eq : r.base.a = p.a)
  (qp : 0 < Q) (qu : Q ≤ 2*e.initialScale)

def treeFactor (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (l n : ℕ) :=
  ENNReal.ofReal 8 * (area (sizeR r B) * velPrice r B U A n * unitFee r B A^l) *
    (timePrice r B A n * ENNReal.ofReal (A*Real.log n) + 1)

lemma price_eq (n : ℕ) (p : LocalTestParams) (qp : 0 < Q) :
    ENNReal.ofReal (tariffQ n p Q) * ENNReal.ofReal (Q^2) =
      ENNReal.ofReal 8 * power n (-1+14*p.chi) := by
  rw [← ENNReal.ofReal_mul (quote_nn ..),tariffQ,div_mul_cancel₀ _ (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  rfl

include st sz qp in
lemma direct (ct₁ : Controlled r B A n (onPin (chair a u₁) B U A u₁))
    (ct₂ : Controlled r B A n (onPin (chair a u₁) B U A u₂))
    (ne : u₁ ≠ u₂) (p : LocalTestParams) :
    (∫⁻ y, (ticket B U p A Q u₁ u₂).majorant y ∂(chair a u₁).pins B U A) ≤
      treeFactor r B U A l n * power n (-1+14*p.chi-p.nu) := by
  let ν := onPin (chair a u₁) B U A
  let _ : ∀ u, IsFiniteMeasure (ν u) := onPin_fin st _
  have a₁ := joint_cost qp (core_size sz) (onPin_mass st (chair a u₁)) ct₁ ct₂
    (sizeR r B) (band n p) U ne
  have a₂ := mask_cost qp (core_size sz) (onPin_mass st (chair a u₁)) ct₁ (sizeR r B) U
  change (∫⁻ y, treeBill n p A (sizeR r B) (Mount.width r B U*Q) Q u₁ u₂ y
    ∂((Measure.pi ν).prod volume)) ≤ _
  unfold treeBill
  rw [lintegral_add_left (measurable_const.indicator (joint_m ..)),
      lintegral_indicator (joint_m ..),lintegral_indicator (mask_m ..),
      setLIntegral_const,setLIntegral_const]
  refine le_trans (add_le_add (mul_le_mul' le_rfl a₁) (mul_le_mul' le_rfl a₂)) (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (quote_nn ..),ENNReal.ofReal_mul (quote_nn ..),treeFactor,
    sub_eq_add_neg,power_plus (zero_lt_one.trans_le st.one) (-1+14*p.chi) (-p.nu)]
  change _ = _ * (power n (-1+14*p.chi) * ENNReal.ofReal (band n p))
  unfold unitFee
  rw [mul_assoc (ENNReal.ofReal 8),mul_left_comm _ (power n (-1+14*p.chi)),
    ←mul_assoc (ENNReal.ofReal 8),←mul_assoc (power n _),←mul_assoc (power n _),←mul_assoc (power n _),mul_comm (power n _) (ENNReal.ofReal 8),←price_eq n p qp]
  ring

end
end CoulombR3.Section3.WindowTest

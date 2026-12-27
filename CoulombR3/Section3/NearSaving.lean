import CoulombR3.Section3.NearIndex
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.NearAngle
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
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

def pool (n : ℕ) := power n (-1+1/10000)
def budget (n : ℕ) (Q : ℝ) := pool n / ENNReal.ofReal Q ^ 2

def Modest (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM A θ : ℝ) (l n : ℕ) :=
  Mount.toll r B U bM A l n * Pivot.estimate r B A (Frame.reach B r U) l n ≤ power n θ

lemma modest (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM A : ℝ) (l : ℕ) (p : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, Modest r B U bM A θ l n :=
  ((Mount.rate_mild r B U bM A l).mul (Pivot.estimate_mild r B A _ l)) θ p

lemma nonzero (p : 0 < Q) : ENNReal.ofReal Q ^ 2 ≠ 0 :=
  pow_ne_zero _ (ENNReal.ofReal_pos.mpr p).ne'

lemma paid_le (p : 0 < Q) {K₁ : ℝ≥0∞}
    (t : K₁ * ENNReal.ofReal Q^2 ≤ pool n) : K₁ ≤ budget n Q :=
  (ENNReal.le_div_iff_mul_le (.inl (nonzero p)) (.inl (by finiteness))).mpr t

include num in
lemma margin (a : Route r H) (mode : Bool) :
    -1+1/10000+θ+Mount.loss r mode+ -(1/1000) ≤ a.targetPower θ := by
  have b : Mount.loss r mode ≤ 60*r.p.nu := by
    unfold Mount.loss; split <;> linarith [r.p.hnu_pos]
  have v := num.paid a r.ha.le
  have d : 0 ≤ debt r := by unfold Specification.debt;positivity [r.ha]
  unfold Route.targetPower
  have u := nu num
  norm_num [mu₁] at v u
  linarith [num.pos]

include num in
lemma saves (h : Mount a) (pn : 1 ≤ (n:ℝ)) (p : 0 < Q) (m : Modest r B U bM A θ l n) :
    budget n Q * Mount.invoice r B U bM A l n h.mark Q (Pivot.price r B U A l n) ≤
      a.target θ := by
  unfold Mount.invoice Pivot.price
  let F := Mount.toll r B U bM A l n
  let G := Pivot.estimate r B A (Frame.reach B r U) l n
  let J := power n (Mount.loss r h.mark)
  let K := power n (-(1/1000))
  let Y := ENNReal.ofReal Q ^ 2
  calc
    _ = (budget n Q * Y) * (F*G) * J * K := by
      change budget n Q * (F * (J * Y) * (G * K)) = _
      ac_rfl
    _ ≤ pool n * power n θ * J * K := by
      have i : budget n Q * Y = pool n := ENNReal.div_mul_cancel (nonzero p) (by finiteness)
      rw [i]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl m) le_rfl) le_rfl
    _ ≤ _ := by
      have u := zero_lt_one.trans_le pn
      unfold pool J K
      rw [←power_plus u,←power_plus u,←power_plus u]
      exact power_le pn (margin num a h.mark)

end
end CoulombR3.Section3.NearAngle

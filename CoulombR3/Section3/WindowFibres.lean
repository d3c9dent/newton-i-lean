import CoulombR3.Section3.WindowVary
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

abbrev Controlled (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (n : ℕ) (μ : Measure RoughPin) :=
  TreeVolume.Control B.Tbar B.T (extent r B) (ceiling r B A) (TreeVolume.fee r B A n) μ

def timePrice (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n : ℕ) :=
  ENNReal.ofReal (TreeVolume.fee r B A n) * ENNReal.ofReal 10 *
    ENNReal.ofReal (257*unitBallVolumeR3*extent r B ^ 2)
def velPrice (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (n : ℕ) :=
  ENNReal.ofReal (TreeVolume.fee r B A n) * ENNReal.ofReal (B.T - -B.Tbar) *
    ENNReal.ofReal (257*unitBallVolumeR3*Mount.width r B U ^ 2)

lemma time_cost {μ : Measure RoughPin} (ctrl : Controlled r B A n μ)
    (E : Set RoughPin) (t : ℝ) (cov : ∀ q ∈ E, |q.1-t| ≤ 5*W) :
    μ E ≤ timePrice r B A n * ENNReal.ofReal W := by
  obtain ⟨m,hp,dom⟩ := ctrl.dom
  let : IsFiniteMeasure (roughPinVelocityLaw (extent r B)) :=
    ⟨(roughPinVelocityLaw_total (extent_pos r B)).trans_lt ENNReal.ofReal_lt_top⟩
  have dom' : μ ≤ ENNReal.ofReal (TreeVolume.fee r B A n) •
      (volume.prod (m.prod (roughPinVelocityLaw (extent r B)))) :=
    by
      refine dom.trans ?_
      have w : FreePin.ref B.Tbar B.T (extent r B) m ≤
          volume.prod (m.prod (roughPinVelocityLaw (extent r B))) :=
        Measure.prod_mono Measure.restrict_le_self le_rfl
      intro E
      rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul' le_rfl (w E)

  unfold timePrice
  rw [mul_right_comm _ (ENNReal.ofReal (257*_*_)),mul_assoc _ (ENNReal.ofReal 10),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10),show 10*W=(t+5*W)-(t-5*W) by ring]
  refine (measure_mono ?_).trans (roughPin_time_window (extent_pos r B) dom')
  intro q eq
  have v := abs_le.mp (cov q eq)
  exact ⟨by linarith,by linarith⟩

lemma vel_cost {μ : Measure RoughPin} (ctrl : Controlled r B A n μ)
    (qp : 0 < Q) (U : Pins.Calibration) :
    μ (Anchor.Model.smallVelocity (Mount.width r B U * Q)) ≤
      velPrice r B U A n * ENNReal.ofReal (Q^2) := by
  unfold velPrice
  rw [mul_assoc _ (ENNReal.ofReal (257*_*_)),← ENNReal.ofReal_mul' (sq_nonneg Q),
    mul_assoc (257*unitBallVolumeR3),←mul_pow]
  exact Anchor.Model.velocity_cost ctrl (extent_pos r B) (mul_pos (Mount.width_pos ..) qp)

end
end CoulombR3.Section3.WindowTest

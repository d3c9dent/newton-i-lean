import CoulombR3.Section3.WindowUnweight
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

variable {I₁ : Type} [Fintype I₁] [DecidableEq I₁]
def mask (W Y : ℝ) (u : I₁) :=
  {y : Config I₁ | y ∈ phaseBall W I₁ ∧ y.1 u ∈ Anchor.Model.smallVelocity Y}

def joint (W Y D : ℝ) (u v : I₁) :=
  {y : Config I₁ | y ∈ mask W Y u ∧ |(y.1 v).1-(y.1 u).1| ≤ 5*D}

lemma mask_m (W Y : ℝ) (u : I₁) : MeasurableSet (mask W Y u) :=
  (phase_meas (W:=W) (V:=I₁)).inter ((Anchor.Model.smallVelocity_m Y).preimage ((measurable_pi_apply u).comp measurable_fst))

lemma joint_m (W Y D : ℝ) (u v : I₁) : MeasurableSet (joint W Y D u v) :=
  (mask_m W Y u).inter (measurableSet_le (show Measurable (fun y : Config I₁ => |(y.1 v).1-(y.1 u).1|) from by fun_prop) (measurable_const (a:=5*D)))

def treeBill (n : ℕ) (p : LocalTestParams) (A W Y Q : ℝ) (u v : I₁) (y : Config I₁) :=
  (joint W Y (band n p) u v).indicator (fun _ => ENNReal.ofReal (tariffQ n p Q * (A*Real.log n))) y +
    (mask W Y u).indicator (fun _ => ENNReal.ofReal (tariffQ n p Q * band n p)) y

def ticket (B : ExtendedBackground) (U : Pins.Calibration) (p : LocalTestParams)
    (A Q : ℝ) (u v : Core a.q a.J) : Specification.Test a where
  seat := chair a u
  majorant := treeBill n p A (sizeR r B) (Mount.width r B U * Q) Q u v
  measurable := (measurable_const.indicator (joint_m ..)).add (measurable_const.indicator (mask_m ..))

include vc el hit rk panel level in
lemma masked (live : (chair a u₁).Lives B U bM d Z A k b hn hc t₀)
    (rp : (chair a u₁).RelationAt P (project a.q t₀) z₂) :
    record a (project a.q t₀) z₂ ∈ mask (sizeR r B) (Mount.width r B U * Q) u₁ := by
  refine ⟨?_,true_velocity vc hit el panel live rp level (forest rk _) (fun _ => rfl)⟩
  change z₂.2 ∈ Metric.closedBall 0 (sizeR r B)
  simpa [Metric.mem_closedBall,dist_zero_right] using root_bounded live vc rp panel

include vc el fl' hit rk panel level in
lemma bill_min (live : (chair a u₁).Lives B U bM d Z A k b hn hc t₀)
    (rp : (chair a u₁).RelationAt P (project a.q t₀) z₂) :
    ENNReal.ofReal (tariffQ n p Q *
      ((if |t₀ (name f)-t₀ (name e)| ≤ 5*band n p then A*Real.log n else 0)+band n p)) ≤
    (ticket B U p A Q u₁ u₂).majorant (record a (project a.q t₀) z₂) := by
  have ok := masked vc hit rk el panel level live rp
  have np : 1 ≤ (n:ℝ) := by linarith [panel.size]
  have tp := quote_nn n p Q
  have bp := band_pos (zero_lt_one.trans_le np) p
  change _ ≤ treeBill _ _ _ _ _ _ _ _ _
  rw [treeBill,indicator_of_mem ok,mul_add]
  split_ifs with h
  · rw [ENNReal.ofReal_add (mul_nonneg tp (mul_nonneg panel.pos.le (Real.log_nonneg np)))
      (mul_nonneg tp bp.le)]
    refine add_le_add ?_ le_rfl
    rw [Set.indicator_of_mem]
    refine ⟨ok,?_⟩
    change |t₀ (label a.q u₂.val)-t₀ (label a.q u₁.val)| ≤ _
    rwa [el,fl']
  rw [mul_zero,zero_add]
  exact le_add_self

end
end CoulombR3.Section3.WindowTest

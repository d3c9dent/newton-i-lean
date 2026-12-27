import CoulombR3.Section3.NearSignal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.NearAngle
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord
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

include vc in
lemma tax (m : Marked r hn hc (a.J.map H.hom) e) : ¬ clear a := by
  intro z
  have p := (vc.2.2.1 _ (Subgraph.edgeSet_mono (mapped_le a.J) m.1)).mp m.2
  obtain ⟨i,t,_⟩ := a.kept _ p
  have v : i.val ∈ a.J.edgeSet := by
    have x := m.1
    rw [Subgraph.edgeSet_map] at x
    obtain ⟨j,h,eq⟩ := x
    have c : j = i.val := embed_inj H (eq.trans t.symm)
    exact c ▸ h
  exact z ⟨i,v⟩ (show label a.q i ∈ a.F from t ▸ p)

def offset (r : Coordinates.Range) := debt r - (scaleMark r + mu₁)

def small (r : Coordinates.Range) (B : ExtendedBackground) (A θ : ℝ) (l n : ℕ) :=
  unitFee r B A ^ l * area (sizeR r B) ≤ power n θ

def bulkBill (a : Route r H) (B : ExtendedBackground) : Bill a :=
  ⟨power n (offset r), phaseBall (sizeR r B) _, phase_meas⟩

lemma small_limit (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (l : ℕ)
    (hp : 0 < θ) : ∀ᶠ n : ℕ in atTop, small r B A θ l n :=
  Mild.const (show unitFee r B A ^ l * area (sizeR r B) ≠ ⊤ by
    have := area_fin (sizeR r B);unfold unitFee;finiteness) _ hp

include num in
lemma balance (a : Route r H) :
    offset r + (θ + slowLoss r) ≤ a.targetPower θ := by
  have h := num.funds
  have d := num.paid a r.ha.le
  have b : 0 ≤ debt r := by unfold Specification.debt;positivity [r.ha]
  have l : 12*coarse r H a.mode * insideCost a.q a.J ≤ 24*(r.g:ℝ)*r.ζ := by
    have u : (insideCost a.q a.J:ℝ) ≤ 2*r.g := by exact_mod_cast inside_le a
    have c : coarse r H a.mode ≤ r.ζ := by
      linarith [(coarse_bounds r H a.mode).2,r.hz,r.p.hlam_pos]
    have v := mul_le_mul c u (Nat.cast_nonneg _) (by linarith [r.hz,r.p.hlam_pos])
    linarith
  unfold offset scaleMark slowLoss Route.targetPower
  linarith [num.base.1,num.base.2,num.funds.2.1,num.funds.2.2,mu₁_pos,r.hz,r.p.hlam_pos,r.p.hnu_lt]

include num vc run in
lemma bulk_ok (m : Marked r hn hc (a.J.map H.hom) e)
    (c : Fintype.card a.J.verts ≤ l) (b : small r B A θ l n) :
    ((bulkBill a B).test (Seat.zero a)).Costs B U A θ := by
  have p := run.ready.setup.prices.one
  apply Bill.cheap
  have h := slow_cost (W:=sizeR r B) run.ready.setup.prices.toStable c (tax vc m)
  refine (mul_le_mul' le_rfl (h.trans (mul_le_mul' b le_rfl))).trans ?_
  change power n (offset r) * _ ≤ _
  rw [←power_plus (zero_lt_one.trans_le p),←power_plus (zero_lt_one.trans_le p)]
  exact power_le p (balance num a)

end
end CoulombR3.Section3.NearAngle

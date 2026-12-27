import CoulombR3.Section3.WindowQuote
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

def quickFactor (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (l n : ℕ) :=
  prepaid A n * (area (sizeR r B) * (velPrice r B U A n+1) * unitFee r B A^l)

lemma quick_mild (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (l : ℕ) (ap : 0 < A) : Mild (quickFactor r B U A l) :=
  (prepaid_mild ap).mul (((Mild.const (area_fin (sizeR r B))).mul
    ((velocity_mild r B U A).add (Mild.const ENNReal.one_ne_top))).mul
      ((Mild.real (ceiling r B A)).pow l))

include num narrow in
lemma quick_gap (a : Route r H) :
    θ + powerAsk r p alpha0 + 15*r.p.nu ≤ a.targetPower θ := by
  have g : (insideCost a.q a.J:ℝ) ≤ 2*r.g := by exact_mod_cast inside_le a
  have t := mul_le_mul_of_nonneg_left g (show 0 ≤ coarse r H a.mode from
    (FirstEquality.top_pos r).le.trans (coarse_bounds ..).1)
  have b := mul_le_mul_of_nonneg_right (show coarse r H a.mode ≤ r.ζ from
    by linarith [(coarse_bounds r H a.mode).2,r.hz,r.p.hlam_pos]) (Nat.cast_nonneg (α:=ℝ) r.g)
  have d := num.funds.2.1
  have u := num.funds.2.2
  have y := num.base.2
  have z := num.base.1
  unfold Route.targetPower powerAsk premium LocalTestParams.chi
  norm_num [mu₁,alpha0,beta0,gamma0] at narrow d u y z ⊢
  linarith only [p.hnu_lt,p.hlamStar_lo,r.hz,r.p.hnu_lt,d,u,y,z,narrow,b,t]

include st qd in
lemma slow_paid :
    power n (slowLoss r) ≤ ENNReal.ofReal (Q^2) * power n (15*r.p.nu) := by
  have pn := zero_lt_one.trans_le st.one
  rw [slowLoss,power_plus pn]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)^(-(1/3:ℝ))) qd 2)
  rw [←Real.rpow_mul_natCast pn.le]
  norm_num

def quickBill (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (p : LocalTestParams) (A Q : ℝ) (u : Core a.q a.J) : Bill a :=
  if clear a then ⟨ask r p n A Q alpha0,mask (sizeR r B) (Mount.width r B U * Q) u,mask_m ..⟩
  else ⟨ask r p n A Q alpha0,phaseBall (sizeR r B) _,phase_meas⟩

include st sz qd qp in
lemma quick_area (u : Core a.q a.J) (p : LocalTestParams) :
    (Seat.zero a).pins B U A (quickBill a B U p A Q u).set ≤
      ENNReal.ofReal (Q^2) *
        (area (sizeR r B) * (velPrice r B U A n+1) * unitFee r B A^l) * power n (15*r.p.nu) := by
  unfold quickBill
  split
  next c =>
    let _ := onPin_fin st (Seat.zero a)
    have ctrl := onPin_ctrl (u:=u) (p₁:=Seat.zero a) st (fun m => c u m.2.1)
    refine (mask_cost qp (core_size sz) (onPin_mass st _) ctrl (sizeR r B) U).trans ?_
    have one : 1 ≤ power n (15*r.p.nu) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_rpow st.one (by positivity [r.p.hnu_pos]))
    refine le_trans ?_ (le_mul_of_one_le_right' one)
    unfold unitFee
    calc
      _ = ENNReal.ofReal (Q^2) * (area (sizeR r B) * velPrice r B U A n *
          ENNReal.ofReal (ceiling r B A)^l) := by ac_rfl
      _ ≤ _ := by gcongr;exact le_self_add
  next c =>
    refine (slow_cost st sz c).trans ((mul_le_mul' le_rfl (slow_paid st qd)).trans ?_)
    calc
      _ = ENNReal.ofReal (Q^2) * (area (sizeR r B) * 1 * unitFee r B A^l) * power n (15*r.p.nu) := by
        rw [mul_one];ac_rfl
      _ ≤ _ := by gcongr; exact le_add_self

end
end CoulombR3.Section3.WindowTest

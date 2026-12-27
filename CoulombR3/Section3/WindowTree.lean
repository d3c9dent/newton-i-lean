import CoulombR3.Section3.WindowTotal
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

variable (room : 100*θ ≤ p.nu) (low : treeFactor r B U A l n ≤ power n θ)

lemma fee_mild (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) :
    Mild fun n => ENNReal.ofReal (TreeVolume.fee r B A n) := by
  refine ((Mild.real (TreeVolume.constant r B A)).mul (Mild.log.pow 3)).mono ?_
  filter_upwards [eventually_ge_atTop 1] with n h
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have f : 1 ≤ TreeVolume.constant r B A := le_max_left ..
  exact le_of_eq (by rw [TreeVolume.fee,ENNReal.ofReal_mul (zero_le_one.trans f),
    ENNReal.ofReal_pow (Real.log_nonneg p)])

lemma velocity_mild (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ) :
    Mild (velPrice r B U A) := ((fee_mild r B A).mul (Mild.real _)).mul (Mild.real _)

lemma tree_mild (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (l : ℕ)
    (ap : 0 < A) : Mild (treeFactor r B U A l) := by
  have v := ((Mild.const (area_fin (sizeR r B))).mul (velocity_mild r B U A)).mul
    ((Mild.real (ceiling r B A)).pow l)
  have t : Mild (timePrice r B A) := ((fee_mild r B A).mul (Mild.real _)).mul (Mild.real _)
  have y := (Mild.real A).times Mild.log (Eventually.of_forall fun _ => ap.le)
  exact ((Mild.real 8).mul v).mul ((t.mul y).add (Mild.const ENNReal.one_ne_top))

include num vc run pr hit pair rk el fl' st sz qp room low in
lemma tree_cost : (ticket B U p A Q u₁ u₂).Costs B U A θ := by
  have ct₁ : ¬discounted a.F a.q (chair a u₁).use u₁.val := fun m => m.2.2 rfl
  have ct₂ : ¬discounted a.F a.q (chair a u₁).use u₂.val := fun m =>
    free_next num vc run pr hit fl' pair.adj (Subgraph.edgeSet_mono (mapped_le a.J) pair.next) m.2.1
  have ne : u₁ ≠ u₂ := fun h => name_ne hn hc pair.adj (el.symm.trans
    ((congrArg (fun j => label a.q j.val) h).trans fl'))
  refine (direct st sz qp (onPin_ctrl st ct₁) (onPin_ctrl st ct₂) ne p).trans
    (le_trans (mul_le_mul' low le_rfl) ?_)
  have z : graphNullity a.J.coe = 0 := (rank_map _ a.conn).trans rk
  rw [←power_plus (zero_lt_one.trans_le st.one),Route.target,Route.targetPower,a.rank_one (by omega)]
  apply power_le st.one
  unfold LocalTestParams.chi
  linarith [p.hnu_pos]

end
end CoulombR3.Section3.WindowTest

import CoulombR3.Section3.WindowFixed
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

def unitRate (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (a : Route r H) (p : LocalTestParams) :=
  debit B A hn hc a * (coeff p n * (A*Real.log n))

include tr in
lemma unit_nn (a : Route r H) (p : LocalTestParams) : 0 ≤ unitRate B A hn hc a p := by
  apply mul_nonneg (debit_nn tr a)
  unfold coeff
  positivity [tr.pos,Real.log_nonneg tr.old]

include tr tab fl' in
lemma vary_in (p : LocalTestParams) (s₁ s₂ : ℝ) :
    ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) *
      ENNReal.ofReal (installment B p s₁ s₂ f) ≤
    clocks B A hn hc (label a.q u₂.val) (insideWindow B f s₁ s₂) *
      ENNReal.ofReal (unitRate B A hn hc a p) := by
  have fin := (tab.law f).finite
  rw [fl',FirstEquality.clocks,comp_apply,show labels hn hc (name f) = f from labels_inverse hn hc _]
  change ENNReal.ofReal (debit B A hn hc a) * _ ≤ _
  rw [←ENNReal.ofReal_mul (debit_nn (hn:=hn) (hc:=hc) tr a)]
  conv_rhs => lhs;rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [←ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  change debit B A hn hc a * (coeff p n * _) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (D_inside tr tab _ _ _) (show 0 ≤ coeff p n by unfold coeff;positivity))
    (debit_nn tr a)) ?_
  unfold unitRate Measure.real
  exact le_of_eq (by ring)

include et tr hit pair rk tab fl' qp qu in
lemma vary_out :
    ENNReal.ofReal (unitRate B A hn hc a p) * clocks B A hn hc (label a.q u₂.val) univ ≤
      ENNReal.ofReal (tariffQ n p Q * (A*Real.log n)) := by
  have fin := (tab.law f).finite
  rw [fl',FirstEquality.clocks,comp_apply,show labels hn hc (name f) = f from labels_inverse hn hc _]
  conv_lhs => rhs;rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [←ENNReal.ofReal_mul (unit_nn tr _ _)]
  apply ENNReal.ofReal_le_ofReal
  change unitRate B A hn hc a p * Pins.weight B A f ≤ _
  rw [tr.bill,unitRate]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (scaled et tr hit pair rk qp qu) (mul_nonneg tr.pos.le (Real.log_nonneg tr.old)))

include vc et tr hit pair rk el fl' root tab legal given run level hm bdm qp qu in
lemma variable_charge (small : (f.dStar B.Tbar).real univ ≤ P.N^(-r.p.a/2)) :
    (ticket B U p A Q u₁ u₂).Captures B U bM d Z A k b hn hc
      (ENNReal.ofReal (installment B p s₁ s₂ f)) := by
  refine ⟨req,legal,reprice vc tr.pos u₂.val inside_m (Pins.eligible_meas tab _ _ legal.2.2)
    (vary_in tr fl' tab p s₁ s₂) ?_⟩
  intro t m x u
  rw [fl'] at m u
  have u' := replaced vc pair rk el fl' root tab legal u small m.2
  rw [update_idem,update_eq_self] at u'
  refine ⟨u',?_⟩
  intro z v
  have c := central vc hit tab legal given u pair.first
  rw [update_of_ne (name_ne hn hc pair.adj)] at c
  have bd := close hit c hm bdm m.1.1
  refine (vary_out et tr hit pair rk fl' tab qp qu).trans (le_trans ?_
    (bill_min vc hit rk el fl' run.panel level u' v))
  have bp := band_pos (zero_lt_one.trans_le tr.old) p
  rw [ite_eq_left (by linarith : |t (name f)-t (name e)| ≤ 5*band n p)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right bp.le) (quote_nn ..))

end
end CoulombR3.Section3.WindowTest

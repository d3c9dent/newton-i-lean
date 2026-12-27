import CoulombR3.Section3.WindowTree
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

def selectTree (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (p : LocalTestParams) (A Q : ℝ) (e₀ f₀ : Sym2 (Fin n)) : Test a :=
  if h : ∃ u : Core a.q a.J, label a.q u.val = e₀ then
    if m : ∃ u : Core a.q a.J, label a.q u.val = f₀ then
      ticket B U p A Q h.choose m.choose
    else ⟨Seat.zero a,fun _ => 0,measurable_const⟩
  else ⟨Seat.zero a,fun _ => 0,measurable_const⟩

def Valid (w : Test a) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM d Z A θ : ℝ) (k b : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (x : ℝ) :=
  w.Costs B U A θ ∧ w.Captures B U bM d Z A k b hn hc (ENNReal.ofReal x)

include num vc run pr hit pair rk st sz qp room low et tr root tab pb level hm bdm ht est dd eq qu in
lemma tree_claim :
    Valid (selectTree a B U p A Q (name e) (name f)) B U bM d Z A θ k b hn hc
      (installment B p s₁ s₂ f) := by
  have l₁ := kept_core rk pair.first
  have l₂ := kept_core rk pair.next
  rw [selectTree,dite_eq_left l₁,dite_eq_left l₂]
  have w := NearAngle.legal vc pb tab pair.grown
  have z := NearAngle.given (B:=B) (A:=A) (hn:=hn) (hc:=hc) pair.first
  refine ⟨tree_cost num vc run pr hit pair rk l₁.choose_spec l₂.choose_spec st sz qp room low,?_⟩
  rcases le_or_gt ((f.dStar B.Tbar).real univ) (P.N^(-p.a/2)) with u|u
  · exact variable_charge et vc run tr hit pair rk l₁.choose_spec l₂.choose_spec root tab w z
      level hm bdm qp qu (by rw [←eq] at u;exact u)
  exact regular_charge et vc run tr hit pair rk l₁.choose_spec l₂.choose_spec root tab w z
    level hm bdm ht est dd eq qp qu u

end
end CoulombR3.Section3.WindowTest

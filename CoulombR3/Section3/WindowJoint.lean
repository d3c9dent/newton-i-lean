import CoulombR3.Section3.WindowFibres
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

variable [∀ v, IsFiniteMeasure (ν v)] {u v' : V} {D₃ : ℝ}
    (small : Fintype.card V ≤ l) (mass : ∀ y, ν y univ ≤ ENNReal.ofReal (ceiling r B A))
    (ctl : Controlled r B A n (ν u)) (ctv : Controlled r B A n (ν v'))

include small mass ctl qp in
lemma mask_cost (W : ℝ) (U : Pins.Calibration) :
    ((Measure.pi ν).prod volume) (mask W (Mount.width r B U * Q) u) ≤
      area W * (velPrice r B U A n * ENNReal.ofReal (Q^2) * ENNReal.ofReal (ceiling r B A)^l) := by
  apply phase_cost (mask_m ..) (fun _ h => h.1)
  intro z
  have m : MeasurableSet {p | (p,z) ∈ mask W (Mount.width r B U * Q) u} :=
    (measurable_id.prodMk measurable_const) (mask_m ..)
  refine (roughPi_update_fiber ν u _ m ?_).trans
    (mul_le_mul' le_rfl (many (le_max_left ..) small mass _))
  intro p
  refine (measure_mono ?_).trans (vel_cost ctl qp U)
  intro x hx
  simpa only [update_self] using hx.2

include small mass ctl ctv qp in
lemma joint_cost (W D₃ : ℝ) (U : Pins.Calibration) (ne : u ≠ v') :
    ((Measure.pi ν).prod volume) (joint W (Mount.width r B U * Q) D₃ u v') ≤
      area W * (timePrice r B A n * ENNReal.ofReal D₃ *
        (velPrice r B U A n * ENNReal.ofReal (Q^2)) * ENNReal.ofReal (ceiling r B A)^l) := by
  apply phase_cost (joint_m ..) (fun _ h => h.1.1)
  intro z
  have m : MeasurableSet {p | (p,z) ∈ joint W (Mount.width r B U * Q) D₃ u v'} :=
    (measurable_id.prodMk measurable_const) (joint_m ..)
  refine (Lag.charge_pair ν m ne (fun _ => univ) (fun _ => MeasurableSet.univ)
    (fun _ _ _ _ _ => mem_univ _) ?_ ?_).trans
    (mul_le_mul' le_rfl (many (le_max_left ..) small mass _))
  · intro p
    refine time_cost ctv _ (p u).1 ?_
    intro x hx
    simpa only [update_self,update_of_ne ne] using hx.2
  · intro p E _ cover
    refine (measure_mono ?_).trans (vel_cost ctl qp U)
    intro x hx
    obtain ⟨y,hy⟩ := cover x hx
    simpa only [update_self,update_of_ne ne] using hy.1.2

end
end CoulombR3.Section3.WindowTest

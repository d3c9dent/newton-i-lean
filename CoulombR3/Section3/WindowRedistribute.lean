import CoulombR3.Section3.WindowReplace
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

variable {ν₀ : V → Measure ℝ} [∀ i, IsFiniteMeasure (ν₀ i)] {E : Set ℝ}
    {F₀ : (V → ℝ) → ℝ≥0∞}

lemma integrate_renew (i : V) (me : MeasurableSet E) (m : Measurable F₀) :
    (∫⁻ v, ν₀ i E * F₀ v ∂Measure.pi ν₀) =
    ∫⁻ v, E.indicator (fun _ => ∫⁻ x, F₀ (update v i x) ∂ν₀ i) (v i) ∂Measure.pi ν₀ := by
  have mj : Measurable (fun v : V → ℝ => ∫⁻ x, F₀ (update v i x) ∂ν₀ i) :=
    (m.comp (measurable_update' (a:=i))).lintegral_prod_right'
  let S := {v : V → ℝ | v i ∈ E}
  have ms : MeasurableSet S := me.preimage (measurable_pi_apply i)
  have mm : Measurable (fun v : V → ℝ =>
      E.indicator (fun _ => ∫⁻ x, F₀ (update v i x) ∂ν₀ i) (v i)) := mj.indicator ms
  refine lintegral_eq_of_lmarginal_eq {i} (measurable_const.mul m) mm ?_
  rw [lmarginal_singleton,lmarginal_singleton]
  funext v
  rw [lintegral_const_mul _ (show Measurable (fun x => F₀ (update v i x)) from m.comp (measurable_update v))]
  simp only [update_self,update_idem]
  rw [lintegral_indicator me,setLIntegral_const,mul_comm]

lemma stitched (q : Branch H) (j : Ed q) (v : TreeVolume.Times q)
    (u : Rest (label q) → ℝ) (x : ℝ) :
    stitch q (update v j x,u) = update (stitch q (v,u)) (label q j) x := by
  funext k
  by_cases h : k = label q j
  · subst k
    rw [update_self]
    exact (congrFun (project_stitch q (update v j x) u) j).trans (update_self ..)
  rw [update_of_ne h]
  unfold stitch
  split
  · rename_i y
    exact update_of_ne (fun t => h (y.choose_spec.symm.trans (congrArg (label q) t))) _ _
  rfl

end
end CoulombR3.Section3.WindowTest

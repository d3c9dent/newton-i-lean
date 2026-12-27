import CoulombR3.Section3.SpreadTick
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 450000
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

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ} {cost : ℝ≥0∞}

variable (bounds : Layout.Scaled n (sizeR r B) (freight r B A n) F Y₁ u₁ J₂)
    (gate : Layout.Gates B L C (Layout.coverSize (sizeR r B) J₂) (sizeR r B))

lemma time_slice {X : Type} [MeasurableSpace X] (f : X → ℝ → ℝ≥0∞)
    (m : Measurable (fun p : X × ℝ => f p.1 p.2)) (x : X) : Measurable (f x) :=
  m.comp (show Measurable (fun t : ℝ => (x,t)) from measurable_const.prodMk measurable_id')

lemma bill_slice {h : Layout G I} {w : V × V} {y₀ : Config I} {H₁ : ℝ} :
    Measurable (h.bill B L C R N H₁ W F Y₁ u₁ y₀ w) := by
  have m := Layout.bill_m (h:=h) (B:=B) (L:=L) (C:=C) (R:=R) (N:=N)
      (H:=H₁) (W:=W) (F₁:=F) (Y:=Y₁) (U:=u₁) w
  exact time_slice (fun x => h.bill B L C R N H₁ W F Y₁ u₁ x w) m y₀

def value (p₁ : Seat a) (B : ExtendedBackground) (L : RoughSpatialField) (A C R F Y₁ u₁ : ℝ) :=
  (actualLayout p₁).group B L C R n (freight r B A n) (sizeR r B) (2*F) Y₁ u₁

lemma value_m : Measurable (value p₁ B L A C R F Y₁ u₁) := Layout.group_m

def spread (a : Route r H) (t₀ : Pins.Times n) (w : a.J.verts × a.J.verts) :=
  Spread.width a.twigs (localTime a t₀) s(w.1,w.2)

def Billable (p₁ : Seat a) (B : ExtendedBackground) (L : RoughSpatialField)
    (A R F Y₁ u₁ J₂ : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (t₀ : Pins.Times n) (z₂ : Phases (Ed a.q) × PhasePoint) :=
  ∃ w, loose a w ∧ (t₀ (side a w) ∈ Icc (-B.Tbar) P.t₁ →
    Section3.total B A (labels hn hc) (side a w) ≤ (n:ℝ) ∧
    Y₁⁻¹ ≤ F*spread a t₀ w*Section3.total B A (labels hn hc) (side a w) ∧
    (actualLayout p₁).initial B L (record a (project a.q t₀) z₂) ∈ Lag.boxPhase R a.J.verts ∧
    (actualLayout p₁).Close w.1 w.2 B L J₂ u₁ (spread a t₀ w)
      (record a (project a.q t₀) z₂) (t₀ (side a w)) (wave P a w (t₀ (side a w))))

include vc s₀ bd bounds gate
theorem payout {T : Set (Pins.Times n)} (ok : ∀ t ∈ T, project a.q t = time₀ →
     p₁.Lives B U bM d Z A k b hn hc t ∧ Billable p₁ B L A R F Y₁ u₁ J₂ hn hc t z₂) :
    omittedIntegral a.q (clocks B A hn hc) T time₀ ≤
      value p₁ B L A C R F Y₁ u₁ (record a time₀ z₂) := by
  refine omitted_law vc s₀.pay time₀ (test:=(actualLayout p₁).bill B L C R n
    (freight r B A n) (sizeR r B) (2*F) Y₁ u₁ (record a time₀ z₂))
    (fun _ => bill_slice) ?_
  intro t m e
  obtain ⟨l,w,g,h⟩ := ok t m e
  refine ⟨w,g,?_⟩
  by_cases z : timeCharge a B A hn hc w (t (side a w)) = 0
  · exact .inl (z.le.trans bot_le)
  obtain ⟨u,p,q,price,h₁,h₂⟩ := billed vc s₀ bd g z
  obtain ⟨mx,mg,y,cl⟩ := h u
  have o := l.realizes vc
  have mp : 0 < Section3.total B A (labels hn hc) (side a w) := by
    rw [weight_id s₀.pay vc.1]
    exact positive_request s₀.pay vc.1 _
  rw [h₂,←e]
  exact Layout.delivery (h:=actualLayout p₁) (t₀:=localTime a t)
    (u:=w.1) (v:=w.2) s₀ bounds gate y (time_local p₁)
    (fun i => Icc_subset_Icc_right o.ends (o.clock i.val))
    (Icc_subset_Icc_right o.ends u) g.len mp mx mg h₁ cl

end
end CoulombR3.Section3.Spread

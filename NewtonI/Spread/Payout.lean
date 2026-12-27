import NewtonI.Spread.Tick

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


open NewtonI.Tree
variable {F : PriceData} {τ u₁ J₂ F₁ Y₁ : ℝ}
lemma time_slice {X : Type} [MeasurableSpace X] (f : X → ℝ → ℝ≥0∞)
    (m : Measurable (fun p : X × ℝ => f p.1 p.2)) (x : X) : Measurable (f x) :=
  m.comp (show Measurable (fun t : ℝ => (x,t)) from measurable_const.prodMk measurable_id')

lemma bill_slice [Short B] {h : Layout G I} {w : V × V} {y₀ : Config I} {H₁ : ℝ} :
    Measurable (h.bill B L C R N H₁ W F₁ Y₁ u₁ y₀ w) := by
  have m := Layout.bill_m (h:=h) (B:=B) (L:=L) (C:=C) (R:=R) (N:=N)
      (H:=H₁) (W:=W) (F₁:=F₁) (Y:=Y₁) (U:=u₁) w
  exact time_slice (fun x => h.bill B L C R N H₁ W F₁ Y₁ u₁ x w) m y₀
def value (p₁ : Seat a) (B : Coarse.Kit) (L : RoughSpatialField)
    (F : PriceData) (C R F₁ Y₁ u₁ : ℝ) :=
  (actualLayout p₁).group B L C R F.N (volumeFee F (capD A)) (ceilingR F) (2*F₁) Y₁ u₁

lemma value_m [Short B] : Measurable (value (A:=A) p₁ B L F C R F₁ Y₁ u₁) := Layout.group_m

def spread (a : Route r H) (t₀ : Pins.Times A.n) (w : a.J.verts × a.J.verts) :=
  CoulombR3.Section3.Spread.width a.twigs (localTime a t₀) s(w.1,w.2)

def Found (P : Trial A) (a : Route r H) (Y₁ F₁ : ℝ) (t₀ : Pins.Times A.n) :=
  ∃ w, loose a w ∧ Y₁⁻¹ ≤ F₁*spread a t₀ w*P.eventW (side a w)

def Billable (P : Trial A) (p₁ : Seat a) (B : Coarse.Kit) (L : RoughSpatialField)
    (R F₁ Y₁ u₁ J₂ : ℝ) (t₀ : Pins.Times A.n) (z₀ : TreeVolume.Config (Ed a.q)) :=
  ∃ w, loose a w ∧ P.eventW (side a w) ≤ P.N^(2:ℝ) ∧
    Y₁⁻¹ ≤ F₁*spread a t₀ w*P.eventW (side a w) ∧
    (actualLayout p₁).initial B L (focus a.J z₀) ∈ boxPhase R a.J.verts ∧
    (t₀ (side a w) ∈ Icc (-B.Tbar) P.P.s →
      (actualLayout p₁).Close w.1 w.2 B L J₂ u₁ (spread a t₀ w)
        (focus a.J z₀) (t₀ (side a w)) (wave P a w (t₀ (side a w))))

lemma edge_time (P : Trial A) (back : P.P.a.a = B.Tbar)
    (stop : A.T = B.T) (e : Physical.Edge A.n) (t : ℝ) (ht : t ∈ edgeSupport P e) :
    t ∈ Icc (-B.Tbar) P.P.s ∧ t ∈ B.interval := by
  have r : (P.G.path e).d ≤ B.Tbar :=
    (min_le_left ..).trans back.le
  have p := (neg_le_neg r).trans ht.1
  exact ⟨⟨p,ht.2⟩,p,ht.2.trans (P.P.duration.trans_eq stop)⟩

variable {z₀ : TreeVolume.Config (Ed a.q)}
lemma time_on_core (p₁ : Seat a) (eq : project a.q t₀ = observedTimes z₀.1)
    (i : Core a.q a.J) :
    ((focus a.J z₀).1 i).1 = localTime a t₀ ((actualLayout p₁).edge i) := by
  rw [localTime,Function.comp_apply,name_local]
  exact (congrFun eq i.val).symm

theorem payout [Short B] (g : Exposure P ch C₀ F)
    (back : P.P.a.a = B.Tbar) (stop : A.T = B.T)
    (bounds : Layout.Scaled F.N (ceilingR F) (volumeFee F (capD A)) F₁ Y₁ u₁ J₂)
    (gate : Layout.Gates B L C (Layout.coverSize (ceilingR F) J₂) (ceilingR F))
    (clocks : ∀ i, (z₀.1 i).1 ∈ B.interval)
    {T : Set (Pins.Times A.n)}
    (ok : ∀ t ∈ T, project a.q t = observedTimes z₀.1 → Billable P p₁ B L R F₁ Y₁ u₁ J₂ t z₀) :
    omittedIntegral a.q P.eventμ T (observedTimes z₀.1) ≤
      value (A:=A) p₁ B L F C R F₁ Y₁ u₁ (focus a.J z₀) := by
  refine omitted_law (P:=P) (observedTimes z₀.1) (test:=(actualLayout p₁).bill B L C R F.N
    (volumeFee F (capD A)) (ceilingR F) (2*F₁) Y₁ u₁ (focus a.J z₀))
    (fun _ => bill_slice) ?_
  intro t m e
  obtain ⟨w,l,mx,mg,y,cl⟩ := ok t m e
  refine ⟨w,l,?_⟩
  by_cases nz : timeCharge P a w (t (side a w)) = 0
  · exact .inl (nz.le.trans bot_le)
  obtain ⟨p,q,price,h₁,h₂⟩ := segment_fee g l nz
  obtain ⟨u,h⟩ := edge_time P back stop _ _ (Support_of_hit nz)
  refine Or.imp (fun k => h₂.trans k) id ?_
  exact Layout.delivery (h:=actualLayout p₁) (t₀:=localTime a t)
    (u:=w.1) (v:=w.2) g.supply.big bounds gate y (time_on_core p₁ e)
    (fun i => clocks i.val) h l.len (P.event_pos _) (by rw [g.size];exact mx) mg h₁ (cl u)

end
end NewtonI.Spread



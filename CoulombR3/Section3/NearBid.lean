import CoulombR3.Section3.NearCoverCost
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

variable (u : Only B A hn hc (a.J.map H.hom) e)
  (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
  (bm : 0 ≤ bM) (fund : Frame.Funds r B U bM l n)
  (tg : Pivot.Tight B data.field n) (source : Pivot.Contact r B A n)
  (paid : Pivot.Rates B (Frame.reach B r U) (spacing U bM) (Mount.width r B U) n)
  (m : Modest r B U bM A θ l n)

variable (fin : Funded B A e)
    (loss : Reduction.loss n (Section3.total B A (labels hn hc)) (a.J.map H.hom) ≤ debt r)
    (bf : 4*(n:ℝ)^(debt r) ≤ (n:ℝ)^(1/10000-mu₀))
    (cy : loopSet ⊤ S₀) (sub : (↑S₀ : Set _) ⊆ (a.J.map H.hom).edgeSet)

def bid (h : Mount a) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (L : RoughSpatialField) (l : ℕ) (Q : ℝ) :=
  h.offer B U bM L l Q (Pivot.lookup h.toFrame r B U L n h.mark)
    (Pivot.lookup_m _) (budget n Q)

include num in
lemma loss_limit : debt r ≤ alpha0 := by
  apply num.funds.2.1.le.trans
  norm_num [alpha0,beta0,gamma0,mu₁]

include num vc run u g pb bm lic ok fund tg source paid m fin loss bf cy sub in
lemma bid_ok (att : h.Attached e) (card : Fintype.card a.J.verts ≤ l)
    (low : (n:ℝ)^(-(1/3:ℝ)) ≤ e.initialScale)
    (level : e.initialScale ≤ Q) (inc : Q ≤ 2*e.initialScale) :
    (bid h B U bM data.field l Q).Costs B U A θ ∧
    (bid h B U bM data.field l Q).Captures B U bM d Z A k b hn hc 1 := by
  have lp := low.trans level
  have qp := (Real.rpow_pos_of_pos (zero_lt_one.trans_le paid.pn) _).trans_le lp
  have leg := legal vc pb (run.ready.tables.tab P vc.1.phys) g
  obtain ⟨w,miss⟩ := absent cy sub
  have lit : Illuminated a B A P := lit_by_loss vc run.panel.pos (loss.trans (loss_limit num))
  have c := Single.lemma_3_22_onechord num vc h att u lit bm paid tg card source run lic
    leg (given u.mem) miss
  have cap := max_price num vc u run.panel.pos (by linarith [run.panel.size]) loss fin inc qp bf
  exact ⟨h.afford fund bm run.panel.law lp c.2.1 c.1 (saves num h paid.pn qp m),
    h.collect num vc g att u lic ok fund bm card level run c.1 cap leg (given u.mem) c.2.2⟩

def response (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (L : RoughSpatialField) (s : Slot l n) : Test a :=
  if z : ∃ h, Matches a s.1 h then bid z.choose B U bM L l (2*bin n s.2)
  else ⟨Seat.zero a,fun _ => 0,measurable_const⟩

def plan (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (L : RoughSpatialField) (l n : ℕ) :
    Plan r n (Fintype.card (Slot l n)) :=
  fun {_H} a j => response a B U bM L ((Fintype.equivFin (Slot l n)).symm j)

end
end CoulombR3.Section3.NearAngle

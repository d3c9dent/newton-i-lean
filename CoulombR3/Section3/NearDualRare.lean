import CoulombR3.Section3.NearDual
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

def twins (r : Coordinates.Range) (B : ExtendedBackground) (A b₀ η : ℝ) (k : ℕ) : Mark :=
  fun {n} {P} hn hc => ∃ I Y, ∃ e : LocalEdge P,
    Grown r B A b₀ η k (labels hn hc) I Y ∧ Marked r hn hc Y e ∧
    Two Y (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁) ∧
    Reduction.loss n (Section3.total B A (labels hn hc)) Y ≤ debt r

def twoPlan (r : Coordinates.Range) (B : ExtendedBackground) (n : ℕ) : Plan r n 1 :=
  fun a _ => (bulkBill a B).test (Seat.zero a)

include num vc run pr in
lemma bulk_capture (m : Marked r hn hc (a.J.map H.hom) e)
    (pair : Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁))
    (loss : Reduction.loss n (Section3.total B A (labels hn hc)) (a.J.map H.hom) ≤ debt r) :
    ((bulkBill a B).test (Seat.zero a)).Captures B U bM d Z A k b hn hc 1 := by
  have p : coarse r H a.mode < mu₁ := by linarith [num.high a,num.pos]
  have h := (slow_high num run pr m).1.trans_eq (name_cost B A hn hc e).symm
  have i := two_edges vc run.panel.pos p (p.trans (scales_lt.trans (slow_large num))) m.1 h pair loss
  refine Bill.capture vc run.ready _ (ENNReal.ofReal_le_ofReal i) ?_
  intro t l z rel
  have h₁ := root_bounded l vc rel run.panel
  change z.2 ∈ Metric.closedBall (0 : PhasePoint) (sizeR r B)
  rwa [Metric.mem_closedBall,dist_zero_right]

include num fk seq in
theorem twins_rare :
    Stop.Rare r B A D₀ Z M₀ (twins r B A b₀ η k) := by
  obtain ⟨_,run⟩ := seq.exists
  refine probability_bound fk run.ready.room (zero_le_one' ℝ) ?_ (seq.mono (fun _ t => t.ready))
  filter_upwards [seq,small_limit r B A (VelocityTest.limit r k η) num.pos] with n run sm _
  have t : ((1:ℕ):ℝ) ≤ (n:ℝ)^θ := by
    rw [Nat.cast_one];exact Real.one_le_rpow run.ready.setup.prices.one num.pos.le
  refine file_covers (twoPlan r B n) t ?_
  intro P hn hc pr hit
  obtain ⟨I,Y,e,g,m,p,l⟩ := hit
  refine enroll g 0 ?_
  intro H a eq _ vc
  subst Y
  exact ⟨bulk_ok num vc run m (Route.inside_size g.done.2.2.2.2.1) sm,
    bulk_capture num vc run pr m p l⟩

end
end CoulombR3.Section3.NearAngle

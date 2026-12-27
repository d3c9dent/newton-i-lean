import NewtonI.Spread.Real
import NewtonI.Speed.Observe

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

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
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


open NewtonI.Seed NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ : PairId A.n}
  {t₁ : Pass bg h₀ H} {a₁ b₁ : ℝ}

open NewtonI.Seed
open CoulombR3.Section3.Coordinates.Tree
variable {t₂ : Pass bg h₀ H} {tm : Timer t₂} {y₀ : TreeVolume.Config (Ed t₂.q)}

def seat (tm : Timer t₂) : Seat t₂ := ⟨tm.atRoot,∅,tm.meas,tm.same,fun _ h => h.elim⟩

lemma true_clock (tm : Timer t₂) (u : Ed t₂.q → RoughPin) :
    (seat tm).clock (inner t₂.J u) = dial tm u := by
  rw [Seat.clock_eq,Seed.dial_eq]
  let q := t₂.q
  let x := t₂.origin
  let v := observedTimes u
  have eq₀ (t : Pins.Times A.n) :
      (gauge q.order.forest q.order.R q.order.z t (q.order.anchors t (tm.atRoot v))).anchor x =
        max (q.order.anchors t (tm.atRoot v) x) 0 := by
    have b := CoulombR3.Section3.Coordinates.Tree.basis t₂.sound.ac t₂.sound.assign
      t₂.sound.sub t₂.sound.mt t (q.order.anchors t (tm.atRoot v))
    rw [Layout.anchor,b.root_time (b.root_iff.mpr t₂.isRoot)]
  change (gauge q.order.forest q.order.R q.order.z (putTimes q v)
    (q.order.anchors (putTimes q v) (tm.atRoot v))).anchor x = (gauge q.order.forest q.order.R
    q.order.z (Tree.pad q v) (q.order.anchors (Tree.pad q v) (tm.atRoot v))).anchor x
  rw [eq₀,eq₀,Order.anchors,Order.anchors,setRoot,setRoot]
  cases h : lock q.order.blank q.order.R q.order.moves x with
  | none => rfl
  | some g =>
    have fg : g ∈ q.order.forest.edgeSet := by
      unfold lock at h
      split at h
      · rename_i p
        obtain ⟨a,b,m,s,_⟩ := p.choose_spec.2
        rw [← Option.some.inj h,← m]
        exact t₂.sound.blank.adj s
      contradiction
    let j : Ed q := ⟨g,edgeSet_mono t₂.sub fg⟩
    change max (pin (putTimes q v (TreeVolume.label q j))) 0 =
      max (pin (Tree.pad q v (TreeVolume.label q j))) 0
    rw [put_eq,Tree.pad_at]

def leg (tm : Timer t₂) (B : Coarse.Kit) (L : RoughSpatialField)
    (y₀ : TreeVolume.Config (Ed t₂.q)) (u : t₂.J.verts) :=
  RoughLeg.ofSpatialFlow L B.zero (g:=0) integrableOn_zero
    ((actualLayout (seat tm)).initial B L (focus t₂.J y₀) u)

lemma at_leg (u : t₂.J.verts) (hs : s ∈ B.interval) :
    NewtonI.Lag.move B L s ((actualLayout (seat tm)).initial B L (focus t₂.J y₀) u) =
      Coarse.vector (leg tm B L y₀ u) s := by
  rw [NewtonI.Lag.move_at hs]
  rfl

lemma step_leg (u : t₂.J.verts) (s : ℝ) :
    Coarse.vector (leg tm B L y₀ u) s =
    atTime B L t₂.twigs t₂.entry (Speed.pins t₂ y₀)
      (dial tm y₀.1) y₀.2 u s := by
  rw [←true_clock tm y₀.1]
  rfl

end
end NewtonI.Spread

import NewtonI.Single.Slot

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 480
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {h f : Ed q} {b : H.verts}
variable {mode : Special} {cl : Times q → ℝ}
variable {board : Desk q (o.father h)} {δ : ℝ} {g' : H.verts → RoughPin}

def readPins (o : Orientation q) (g : H.verts → RoughPin) (k : Ed q) := g (o.child k)
def clocks (o : Orientation q) (g : H.verts → RoughPin) := observedTimes (readPins o g)

structure Snapshot (P : Trial A) (bg : Physical.Background) (o : Orientation q) (h : Ed q)
    (mode : Special) (δ : ℝ) (cl : Times q → ℝ) (use : Set (Ed q))
    (board : Desk q (o.father h)) (B : Kit) (D : RoughSpatialField)
    (g : H.verts → RoughPin) (z : PhasePoint) : Prop where
  rate : Rates P bg
  at_h : Spec P h mode δ (clocks o g)
  time : slot h use cl (clocks o g) ∈ P.P.J
  pin : PinAt P (physicalEdge P q h) (slot h use cl (clocks o g))
  value : pointAt (H:=H) P (o.child h) (o.father h) (slot h use cl (clocks o g)) =
    unbend h use (clocks o g) (g (o.child h)).2
  close : ∀ y : H.verts, ∀ r ∈ P.P.J,
    ‖P.P.z r y - board.path B D (g,z) y r‖ ≤ TreeVolume.allowance P.N

lemma static_path {desk : Desk q x} (plain : Plain desk a₁)
    (outside : Outside desk a₁ b₁) (r : RoughPin) :
    desk.path B D (update g a₁ r,z₃) b₁ t = desk.path B D (g,z₃) b₁ t := by
  unfold Desk.path roughOrbit
  dsimp only
  refine Eq.trans (congrArg (fun a : RoughVertexForces H.verts (-B.Tbar) B.T =>
    (roughArrayForest q.tree desk.tree x a B.zero ∅ (update g a₁ r)).vertexAt D B.zero
      (a.integrable b₁) (fun _ => z₃) b₁ t) (plain.static B g r)) ?_
  exact roughArrayForest_update_outside q.tree desk.tree x (pulses B desk.tree x desk.marks g)
    D B.zero g (fun _ => z₃) r outside t

lemma common_time {t : ℝ} (p : t ∈ P.P.J) (q : t ∈ Q.P.J) : t ∈ P.commonSet Q :=
  ⟨p.1,le_min p.2 q.2⟩

lemma same_positions (a : Snapshot P bg o h mode δ cl use board B D g z₃)
    (c : Snapshot Q bg o h mode δ cl use board B D g' z₃)
    (eq : ∀ i, ¬ loose (o.father h) (o.child h) i → ∀ t,
        board.path B D (g,z₃) i t = board.path B D (g',z₃) i t) :
    ∀ u ∈ P.commonSet Q, Slow.beside P Q (physicalEdge P q h) u (nearSize P.N) := by
  intro u hu
  have l (y : H.verts) (n : ¬loose (o.father h) (o.child h) y) :
      ‖P.P.X y u-Q.P.X y u‖ ≤ nearSize P.N ∧ ‖P.P.V y u-Q.P.V y u‖ ≤ nearSize P.N := by
    have p := a.close y u (P.common_left Q hu)
    have q := c.close y u (P.common_right Q hu)
    rw [eq _ n] at p
    rw [norm_sub_rev] at q
    have k : ‖P.P.z u y-Q.P.z u y‖ ≤ nearSize P.N := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add p q).trans ?_)
      have m := mono a.rate.big (-(1/10:ℝ))
      exact (m.add a.rate.big m).bound (by norm_num [fee])
    exact ⟨(norm_fst_le _).trans k,(norm_snd_le _).trans k⟩
  have d := l (o.father h) (by simp [loose])
  have e := l (o.child h) (by simp [loose])
  rw [physical_eq P o]
  intro i hi
  rcases Edge.orientation (o.ne h) with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at hi <;>
    rcases hi with rfl|rfl <;> assumption

end
end NewtonI.Coarse.Single


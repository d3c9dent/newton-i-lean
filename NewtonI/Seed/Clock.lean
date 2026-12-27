import NewtonI.Seed.Picture

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t} {u : Pins.Times A.n}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)} {b : ℝ≥0∞}
variable {r : Bid A t.q} {tm : Timer t}

open Specification (inner TimeLocal PinsOut PinsIn combine project_combine)
open CoulombR3.Section3.Coordinates.Tree PinMoment
variable {V : H.coe.Subgraph} {x₀ : H.verts} {u₀ : TreeVolume.Times q → H.verts → ℝ}
  {r₀ : CoulombR3.Section3.Coordinates.Range} {a₁ : Ed q → RoughPin}

def grid (q : Branch H) (v : TreeVolume.Times q) (u : H.verts → ℝ) :=
  gauge q.order.forest q.order.R q.order.z (Tree.pad q v)
    (setRoot q.order.blank q.order.R q.order.moves (Tree.pad q v) u)

def reading (q : Branch H) (x : H.verts) (u : TreeVolume.Times q → H.verts → ℝ)
    (a : Ed q → RoughPin) :=
  (grid q (observedTimes a) (u (observedTimes a))).anchor x

lemma dial_eq (tm : Timer t) :
    dial tm = reading t.q t.origin tm.atRoot := by
  funext a
  unfold dial layout lay gaugeAt roots blank reading grid Order.blank
  rw [(frame t).forest,(frame t).pair,(frame t).root]

lemma same_times (lk : LocalLock q.order V) (snd : q.order.Sound r₀)
    (sub : q.order.forest ≤ q.tree) (root : x₀ ∈ V.verts) (fixed : q.order.z x₀ = x₀)
    (lt : TimeLocal V u₀ x₀) {a' : Ed q → RoughPin} 
    (val : ∀ e : Ed q, e.val ∈ V.edgeSet → observedTimes a₁ e = observedTimes a' e) :
    reading q x₀ u₀ a₁ = reading q x₀ u₀ a' := by
  have eq₀ : ∀ v : TreeVolume.Times q,
      (grid q v (u₀ v)).anchor x₀ =
        max (setRoot q.order.blank q.order.R q.order.moves (Tree.pad q v) (u₀ v) x₀) 0 := by
    intro v
    have b : CoulombR3.Section3.Coordinates.Tree.Basis (grid q v (u₀ v)) q.order.forest q.order.R q.order.z
        (Tree.pad q v) (setRoot q.order.blank q.order.R q.order.moves (Tree.pad q v) (u₀ v)) :=
      CoulombR3.Section3.Coordinates.Tree.basis snd.ac snd.assign snd.sub snd.mt _ _
    rw [Layout.anchor,b.root_time (b.root_iff.mpr fixed)]
  unfold reading
  rw [eq₀,eq₀,setRoot,setRoot]
  cases h : lock q.order.blank q.order.R q.order.moves x₀ with
  | none => simp [lt _ _ val]
  | some g =>
    have mem := lk.2.2 _ root g h
    have fg : g ∈ q.order.forest.edgeSet := by
      unfold lock at h
      split at h
      · rename_i t
        obtain ⟨x,y,w,p,_⟩ := t.choose_spec.2
        rw [← Option.some.inj h,← w]
        exact snd.blank.adj p
      contradiction
    let j : Ed q := ⟨g,edgeSet_mono sub fg⟩
    change max (pin (Tree.pad q (observedTimes a₁) (TreeVolume.label q j))) 0 =
      max (pin (Tree.pad q (observedTimes a') (TreeVolume.label q j))) 0
    rw [Tree.pad_at,Tree.pad_at,val j mem]

lemma same_gauge (lk : LocalLock q.order V) (snd : q.order.Sound r₀)
    (sub : q.order.forest ≤ q.tree) (root : x₀ ∈ V.verts) (fixed : q.order.z x₀ = x₀)
    (lt : TimeLocal V u₀ x₀) {a' : Ed q → RoughPin} (eq : inner V a₁ = inner V a') :
    reading q x₀ u₀ a₁ = reading q x₀ u₀ a' :=
  same_times lk snd sub root fixed lt fun e he =>
    congrArg Prod.fst (congrFun eq ⟨e,he⟩)

lemma dial_inner (tm : Timer t) (a : PinsIn t.q t.J) (u w : PinsOut t.J) :
    dial tm (combine t.tree t.turn t.origin (a,u)) = dial tm (combine t.tree t.turn t.origin (a,w)) := by
  rw [dial_eq]
  apply same_gauge t.lock t.sound t.sub t.stay t.isRoot tm.same
  exact (congrArg Prod.fst (project_combine t.held t.away t.stay (a,u))).trans
    (congrArg Prod.fst (project_combine t.held t.away t.stay (a,w))).symm

end
end NewtonI.Seed



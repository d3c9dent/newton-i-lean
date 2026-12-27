import NewtonI.Seed.Write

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

variable {I J D₀ : Full A.n} {L : LocalTestParams} {u₀ : ℝ → Prop}
  {X₀ : Chart A} {j : ℕ} {b η δ : ℝ}
variable {r : ℕ} {M : SimpleGraph H.verts} {L₀ : List (Sym2 H.verts)}
    {V : H.coe.Subgraph} {x : V.verts} {cut : Option (Sym2 V.verts)}
    {ρ : H.verts → H.verts}
open NewtonI.Forest

variable {X₁ K : List (Sym2 H.verts)} {Y : List (Sym2 V.verts)}
    {zi : V.verts → V.verts} {T : Finset (Sym2 H.verts)}
    {π : CoulombR3.Section3.Coordinates.Plan H.verts}
open CoulombR3.Section3.Coordinates.Tree

/-- Restored tree and replay for a specified subgraph. The two lists
remain identifiable even when no edge is prescribed for removal. -/
structure ChosenPlan (P : Trial A) (bg : Background) (V : H.coe.Subgraph) (x : V.verts)
    (cut : Option (Sym2 V.verts)) (p : PinLedger.Plan H) (q : Branch H) : Prop where
  valid : p.Valid bg P
  frame : Frame p q
  list : q.deleted = p.L
  eq : q.order.π.omitted = p.L.toFinset
  mid : q.order.π.middle = cut.map (embedEdge V)
  missing : ∀ e, q.order.π.middle = some e → e ∉ covered q.order.π.inside
  short : q.order.π.count ≤ p.L.length
  written : q.order.Written (pinRates P bg p)
  locked : LocalLock q.order V
  sizes : Specification.Lengths q V
  stay : ∀ a b, q.order.forest.Reachable a b → b ∈ V.verts → q.order.z a ∈ V.verts
  center : graphNullity V.coe = 0 → q.order.z x.val = x.val
  path : ∀ u v, u ∈ V.verts → v ∈ V.verts → ∀ t : q.order.forest.Walk u v, t.IsPath →
    ∀ e ∈ t.edges, e ∈ V.edgeSet
  long : eight V q.tree
  ask : ∀ f, cut = some f → embedEdge V f ∈ q.deleted ∧ embedEdge V f ∉ q.tree.edgeSet
  inside : ∃ X Y, q.deleted = removals V X Y ∧ covered q.order.π.outside = X.toFinset ∧
      q.order.π.core = lift Subtype.val Y ∧
      q.tree ⊓ V.spanningCoe = restoreBridges V.spanningCoe (Y.map (embedEdge V)) ∧
      (cut = none → graphNullity V.coe = 1 → ∃ f, Y = [f] ∧ f ∈ cyclic V.coe ∧
        ∀ e ∈ cyclic V.coe, SyncPin.W P H (embedEdge V f) ≤ SyncPin.W P H (embedEdge V e))

theorem ReadySeed.compile (w : ReadySeed P bg err V x cut r M) (con : H.Connected) :
    ∃ p q, ChosenPlan P bg V x cut p q := by
  obtain ⟨X,Y,K,j,js,pat,ac,ext,off,nd,sz,sub,keep,tree,restore,res,_,_,bound,path,long,ask,least,
    S,Q,W,T,pre,_,inner,z,ins,tr,ass,ori,rt,stay,rd,reach⟩ := w.reduce
  have log : logged P bg r V M x K X Y cut j z inner :=
    ⟨⟨S,Q,W,T,pre,tr,rd⟩,ins,ac,⟨off,nd,ass,rt,reach⟩,keep⟩
  have small := w.inner log pat ask
  obtain ⟨p,π,v,del,⟨u,lk⟩,st,ct⟩ := w.write log sz sub tree restore ori bound stay small
  let c : Order H := ⟨π,p.M,p.z⟩
  have eq : c.π.omitted = p.L.toFinset := by
    change covered π.outside ∪ π.core = _
    rw [del,u.out,u.inn,removals,List.toFinset_append]
    rfl
  have f : c.forest = p.U := forest_eq _ eq
  have ff : c.forest = leftOver V X Y := by
    rw [f,PinLedger.Plan.U,del];rfl
  have len : c.π.count ≤ p.L.length := by
    change π.outside.length + π.inside.length ≤ _
    rw [u.pos,del,removals,List.length_append,List.length_map]
    exact Nat.add_le_add js u.len
  let q : Branch H := ⟨c,p.L⟩
  have tt : q.tree = restoreBridges H.coe (removals V X Y) := by change restoreBridges H.coe p.L = _; rw [del]
  refine ⟨p,q,v,⟨f,rfl,rfl,rfl⟩,rfl,eq,u.middle,u.dis,len,?_,?_,?_,?_,ct,?_,?_,?_,?_⟩
  · change c.Written _
    constructor
    · unfold Order.blank;rw [f];exact u.outer
    · unfold Order.blank;rw [f];exact u.inner
  · change LocalLock c V
    unfold LocalLock Order.blank
    rw [f]
    exact lk
  · constructor
    · change (covered π.outside).card + _ ≤ _
      rw [u.out]
      exact (Nat.add_le_add_right (List.toFinset_card_le X) _).trans (w.outer con ac ext)
    · intro m
      change π.core.card ≤ _
      rw [u.inn]
      exact (List.toFinset_card_le _).trans (by rw [List.length_map];exact small m)
    · change ∀ e ∈ covered π.outside, _
      rw [u.out]; exact fun e m => off e (List.mem_toFinset.mp m)
    · change ∀ e ∈ π.core, _
      rw [u.inn];exact Specification.core_inside pat w.pr.present
  · change ∀ a b, c.forest.Reachable a b → _
    rw [ff];exact st
  · change ∀ u v, u ∈ V.verts → v ∈ V.verts → ∀ t : c.forest.Walk u v, t.IsPath →
      ∀ e ∈ t.edges, e ∈ V.edgeSet
    rw [ff];exact path
  · rw [tt];exact long
  · rw [tt,show q.deleted = removals V X Y from del];exact ask
  refine ⟨X,Y,del,u.out,u.inn,by rw [tt];exact res,?_⟩
  intro t rank
  obtain ⟨f,l,m,b,_⟩ := least t rank
  exact ⟨f.val,l,m,b⟩

end
end NewtonI.Seed


import CoulombR3.Section3.CoordinatesConnect
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Reduction.Blocks Layout
namespace Replay
variable {V : Set (Fin n)} {M : SimpleGraph V} {L : Layout V}
  {W : Type} [Fintype W] {D R : SimpleGraph W} {f : W → V} {d : V → ℕ}
  {o : Option R.ConnectedComponent} {S J B : Finset (Live D R)} {e g : Live D R}
  {v w : R.ConnectedComponent} {x y : W}
attribute [local instance high] liveEq

open Sync

variable {G₀ : SimpleGraph W} {A₁ : G₀.Subgraph} {K₁ : Finset (Live D R)}
theorem exterior_size {o₁ : W} (h : Reduction.Blocks.Exterior A₁ D R o₁)
    {N η α b₀ a β δ : ℝ} {w : Sym2 W → ℝ} {g k : ℕ} {I : G₀.Subgraph}
    (hn : 1 < N) (ha : 0 < α) (small : a < α) (hb : b₀ ≤ β)
    (bp : 0 < β) (bu : β < 1) (hd : 0 < δ) (hs : δ < 1/10)
    (endA : Reduction.Ended N η α b₀ w g k I A₁) (cap : size g β ≤ k)
    (rank : graphNullity G₀ < g)
    (tree : ∀ H : G₀.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β⌉₊+1 →
      ∏ e ∈ Reduction.edges H, w e ≤ N^(1+δ))
    (fuse : ∀ e ∈ R.edgeSet, e ∉ A₁.edgeSet → N^β < w e)
    (link : ∃ e ∈ K₁, ∀ f ∈ K₁, EdgeChain left right K₁ e f)
    (core : Core left right (some (R.connectedComponentMk o₁)) K₁)
    {a' b' : ℕ → ℝ} {i : ℕ} (wa : a' i = N^(-a)) (wb : b' i = N^β) (ab : a' i ≤ b' i)
    (ready : Ready left right (some (R.connectedComponentMk o₁)) K₁ i
      (fun e => priority R w e.val) a' b') 
    (x : Live D R) (hx : x ∈ K₁) :
    (liftedComponent h.2.1 K₁ (ends x.val).1).edgeSet.ncard ≤ k := by
  have no := root_excluded h hn ha small hb bp bu hd hs endA cap rank tree fuse link core wa wb ab ready
  have away (u) (m : R.connectedComponentMk u ∈ active K₁) : u ∉ A₁.verts :=
    fun z => no (((h.2.2.1 u).mpr z) ▸ m)
  have pairs : LocalPairs K₁ := by
    refine ⟨?_,fun u v t m => h.2.2.2.2.2.1 _ _ _ (away u m)⟩
    intro u v m r
    exact h.2.2.2.2.1 u v (away u m) (away v (ConnectedComponent.sound r ▸ m)) r
  have use : Core left right none K₁ := by
    intro e m v t _
    exact core e m v t (fun eq => no ((Option.some.inj eq).symm ▸
      (show v ∈ active K₁ from active_iff.mpr ⟨e,m,t⟩)))
  have rd : Ready left right none K₁ i (fun e => w e.val) a' b' := by
    refine ⟨fun e m => by simpa [priority,e.property.2] using ready.1 e m,?_⟩
    rintro e ⟨m,n,l,r,_⟩
    have ne (v) (t : touches left right e v) : some (R.connectedComponentMk o₁) ≠ some v :=
      fun eq => no ((Option.some.inj eq).symm ▸ (show v ∈ active K₁ from active_iff.mpr ⟨e,m,t⟩))
    simpa [priority,e.property.2] using ready.2 e ⟨m,n,l,r,ne _ (.inl rfl),ne _ (.inr rfl)⟩
  have fu (u v) (m : R.connectedComponentMk u ∈ active K₁) (a : R.Adj u v) :
      b' i < w s(u,v) := by rw [wb]; exact fuse _ a (fun z => away u m (A₁.edge_vert z))
  have tree' : ∀ H : D.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β⌉₊+1 →
      ∏ e ∈ Reduction.edges H, w e ≤ N^(1+δ) :=
    fun H c => tree (asSub h.1 H) ⟨c.coe⟩
  exact (local_bounds h.2.1 pairs link use rd hn bp bu hd hs wb fu tree'
    ((rank_mono h.1).trans_lt rank) x hx).1.le.trans cap

end Replay

end
end CoulombR3.Section3.Coordinates

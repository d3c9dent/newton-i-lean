import CoulombR3.Section3.CoordinatesInjective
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
variable {i j g₀ k : ℕ} {N δ : ℝ} {a₀ b₀ α β : ℕ → ℝ} {μ : Sym2 W → ℝ}
    {q : Sym2 W → ℝ → ℝ} {C : Finset (Sym2 W)} {T : Finset (Live D R)}
    {D' F' : SimpleGraph W} {Z : Finset (Sym2 V)}

lemma short_cycle (sub : R ≤ D) (m : e ∈ B) (l : loopSet D' C) (h : e.val ∈ C)
    (path : ∀ f ∈ C, f ≠ e.val → f ∈ (liftGraph B).edgeSet) :
    C.card ≤ (liftedComponent sub B (ends e.val).1).edgeSet.ncard := by
  obtain ⟨v,p,cp,rfl⟩ := l
  have inc (f) (b : f ∈ p.edges) : f ∈ (liftGraph B).edgeSet := by
    by_cases r : f = e.val
    · rw [r]; exact (lift_mem B e).mpr m
    exact path _ (List.mem_toFinset.mpr b) r
  let t := p.transfer (liftGraph B) inc
  have start : (ends e.val).1 ∈ t.toSubgraph.verts := by
    have a : e.val ∈ t.toSubgraph.edgeSet := by
      rw [Walk.edgeSet_toSubgraph]; change e.val ∈ t.edges
      simpa [t,Walk.edges_transfer] using h
    rw [← ends_eq e.val] at a
    exact t.toSubgraph.edge_vert a
  have go : (liftGraph B).Reachable (ends e.val).1 v :=
    (t.toSubgraph_connected.coe.preconnected ⟨_,start⟩ ⟨_,t.start_mem_verts_toSubgraph⟩).map t.toSubgraph.hom
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_
  intro f hf
  exact lifted_walk sub B _ t go f (by simpa [t,Walk.edges_transfer] using hf)

structure Limits (D R : SimpleGraph W) (μ : Sym2 W → ℝ) (q : Sym2 W → ℝ → ℝ)
    (N δ : ℝ) (g k : ℕ) (a₀ b₀ α β : ℕ → ℝ) : Prop where
  hn : 1 < N
  hd : 0 < δ
  hs : δ < 1/10
  sub : R ≤ D
  mt : Matching R
  rank : graphNullity D < g
  cap : ∀ i < 2*g, size g (β i) ≤ k
  prof : Profile D R μ q g N δ a₀ b₀ α β

variable (u : Limits D R μ q N δ g₀ k a₀ b₀ α β)
include u
theorem Limits.bound (hi : i < 2*g₀)
    (link : ∃ e ∈ B, ∀ f ∈ B, EdgeChain left right B e f)
    (core : Core left right none B)
    (ready : Ready left right none B i (fun e => μ e.val) a₀ b₀)
    (m : e ∈ B) (l : loopSet D' C) (h : e.val ∈ C)
    (path : ∀ f ∈ C, f ≠ e.val → f ∈ (liftGraph B).edgeSet) : C.card ≤ k := by
  obtain ⟨bp,bu,eq,_,f,r⟩ := u.prof i hi
  exact (short_cycle u.sub m l h path).trans ((unrooted_bounds u.sub u.mt link core ready
    u.hn bp bu u.hd u.hs eq f r.1 u.rank e m).1.le.trans (u.cap i hi))

theorem Limits.high (hi : i < 2*g₀) (l : loopSet D C)
    (h : ∀ f ∈ C, b₀ i < μ f) : C.card ≤ k := by
  obtain ⟨bp,bu,eq,_,_,r⟩ := u.prof i hi
  have bound := loop_small (k:=⌈2/β i⌉₊+1) u.hn bp (by linarith [u.hd] : -1 < δ)
    (by rw [Nat.add_sub_cancel]; linarith [u.hs,(div_le_iff₀ bp).mp (Nat.le_ceil (2/β i))])
    μ r.1 C l (eq ▸ h)
  have z := lifted_size (d:=0) (v:=⌈2/β i⌉₊) bp bu (by omega : 0 < g₀) (by omega)
  have cap := u.cap i hi
  omega

end Replay

end
end CoulombR3.Section3.Coordinates

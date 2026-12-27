import CoulombR3.Section3.CoordinatesExteriorSize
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
variable {D₀ F₀ : SimpleGraph V} {A₀ : D₀.Subgraph} {z : V → V}
  {X P₀ : List (Sym2 V)} {Y : List (Sym2 A₀.verts)} {o₀ : A₀.verts}
  {zi : A₀.verts → A₀.verts}

variable {N η α b₀ : ℝ} {g₀ k : ℕ} {w₀ : Sym2 V → ℝ}

variable {rate : Rates V} {δ : ℝ} {β γ : ℕ → ℝ} {q₀ : Sym2 V → ℝ → ℝ}
    {i j : ℕ} {Z : Finset (Sym2 V)}
attribute [local instance high] liveEq

structure EndData (A₀ : D₀.Subgraph) (M : SimpleGraph V)
    (w₀ : Sym2 V → ℝ) (q₀ : Sym2 V → ℝ → ℝ) (N δ η α b₀ : ℝ) (g k : ℕ)
    (rate : Rates V) (γ β : ℕ → ℝ) : Prop where
  main : Limits D₀ M w₀ q₀ N δ g k rate.lo rate.hi γ β
  ha : 0 < α
  ended : Reduction.Ended N η α b₀ w₀ g k A₀ A₀
  heavy : ∀ e ∈ M.edgeSet, N^η < w₀ e
  low : ∀ i < 2*g, γ i < α ∧ b₀ ≤ β i ∧ rate.lo i = N^(-γ i)

variable (h : EndData A₀ M w₀ q₀ N δ η α b₀ g₀ k rate γ β)
    (o' : A₀.verts) (ac : (A₀.spanningCoe.deleteEdges {e | e ∈ P₀}).IsAcyclic)
include h

lemma EndData.split : Split A₀ M :=
  split_of_end h.main.sub h.main.mt h.ended h.heavy

include ac in
theorem EndData.pay (o' : A₀.verts) (ex : Export D₀ F₀ id w₀ q₀ N γ k rate) (hj : j ≤ 2*g₀) :
    let R := shell A₀ M P₀
    let D := trim D₀ A₀.spanningCoe P₀
    Pays (D:=D) (fixed R o'.val) id rate (priority R w₀) (BatchSync D₀ F₀ q₀ w₀ N γ) j := by
  intro R D i hi B T link core ready tk _ _ pay e he
  have ext := h.split.exterior o' ac
  have small := hi.trans_le hj
  obtain ⟨r,l,wa⟩ := h.low i small
  obtain ⟨bp,bu,wb,ab,fu,d⟩ := h.main.prof i small
  have high (f) (m : f ∈ R.edgeSet) (nA : f ∉ A₀.edgeSet) : N^(β i) < w₀ f := by
    dsimp only [R,shell] at m
    rw [edgeSet_sup] at m
    have mm := m.resolve_left (fun t => nA (edgeSet_mono (restoreBridges_le _ _) t))
    rw [← wb]
    exact fu f (edgeSet_mono (show M.deleteEdges A₀.edgeSet ≤ M from deleteEdges_le _) mm)
  have m := (Finset.mem_sdiff.mp he).1
  have sz := exterior_size ext h.main.hn h.ha r l bp bu h.main.hd h.main.hs h.ended
    (h.main.cap i small) h.main.rank d.1 high link core wa wb ab ready e m
  obtain ⟨C,v,b,path,span⟩ := pay e he
  have heavy : rate.lo i < w₀ e.val := by
    simpa [priority,e.property.2] using ready.1 e m
  exact ex.chord i _ C v b heavy (fun f s n => (path _ s n).2) span
    ((short_cycle ext.2.1 m b v (fun f s n => edgeSet_mono (lift_mono tk) (path _ s n).1)).trans sz)

end Replay

end
end CoulombR3.Section3.Coordinates

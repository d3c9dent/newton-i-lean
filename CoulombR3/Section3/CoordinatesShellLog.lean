import CoulombR3.Section3.CoordinatesShellPay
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

def ShellLog (A₀ : D₀.Subgraph) (M F₀ : SimpleGraph V) (o : A₀.verts)
    (P₀ X : List (Sym2 V)) (w₀ : Sym2 V → ℝ) (q₀ : Sym2 V → ℝ → ℝ) (N : ℝ)
    (a b γ : ℕ → ℝ) (j : ℕ) (z : V → V) :=
  let R := shell A₀ M P₀
  let D := trim D₀ A₀.spanningCoe P₀
  ∃ S Q W H, firstPrune D R o.val S Q ∧
    BoundTrace D R (fixed R o.val) (priority R w₀) a b (fun v => z (pick v))
      (BatchSync D₀ F₀ q₀ w₀ N γ) 0 S X j W H ∧
    ∀ v e, (v,e) ∈ Q++W → e.val ∈ F₀.edgeSet ∧
      ∃ x y, s(x,y) = e.val ∧ R.connectedComponentMk y = v ∧
        (F₀.deleteEdges {e.val}).Reachable (z y) x

variable (h : EndData A₀ M w₀ q₀ N δ η α b₀ g₀ k rate γ β)
  (ac : (A₀.spanningCoe.deleteEdges {e | e ∈ P₀}).IsAcyclic)
  (s : Site L A₀ F₀ z Y zi)
  (log : ShellLog A₀ M F₀ o₀ P₀ X w₀ q₀ N rate.lo rate.hi γ j z)
include h ac log

lemma shell_mem : ∀ e ∈ X, e ∈ D₀.edgeSet := by
  obtain ⟨_,_,_,_,_,tr,_⟩ := log
  exact fun e m => edgeSet_mono (h.split.exterior o₀ ac).1 (trace_mem tr e m).1

include s in
theorem from_shell (r : L.Rooted M d)
    (ex : Export D₀ F₀ id w₀ q₀ N γ k rate) (hj : j ≤ 2*g₀)
    (nd : X.Nodup) (sk : ∀ e ∈ X, e ∉ F₀.edgeSet)
    (dis : Disjoint X.toFinset (lift Subtype.val Y)) :
    ∃ l, Manual L M rate (lift Subtype.val Y) 0 l j ∧ covered l = X.toFinset := by
  obtain ⟨S,Q,W,H,pre,tr,en⟩ := log
  have rd : ReadLog L id (Q++W) := by
    intro v e a
    obtain ⟨b,x,y,k,m,o⟩ := en v e a
    rw [← k] at b o
    exact ⟨x,y,k,m,s.dir.of_path b o⟩
  have a := (outer_start h.split ac s o₀).prune pre (rd.split.1.log r.ord)
  have g : Skipped L id X := fun x y m b => sk s(x,y) m (s.dir.adj b)
  obtain ⟨l,b,m,_⟩ := trace_manual (h.split.outer o₀ ac) r
    (fun e => by simpa [priority,e.property.2,across] using ex.mass e.val)
    tr (h.pay ac o₀ ex hj) a rd.split.2 g nd (by simpa using dis) (marked_support h.split ac o₀ Y)
  exact ⟨l,b,by simpa using m⟩

end Replay

end
end CoulombR3.Section3.Coordinates

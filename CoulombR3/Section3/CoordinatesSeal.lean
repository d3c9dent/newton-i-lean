import CoulombR3.Section3.CoordinatesAssembly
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

variable {rate : Rates V} {z : W → W} {A : List (Sym2 W)}

theorem from_sealed (c : Chart M f R none) (h : L.Rooted M d)
    (u : Limits D R μ q N δ g₀ k rate.lo rate.hi α β)
    (ex : Export D (D.deleteEdges {e | e ∈ A}) f μ q N α k rate)
    (s : Sealed D R μ q N rate.lo rate.hi α i A z)
    (nd : A.Nodup) (cnt : i+A.length ≤ 2*g₀)
    (law : RowMap L D R f A z) :
    ∃ l, Manual L M rate ∅ i l (i+l.length) ∧ covered l = lift f A ∧ l.length ≤ A.length := by
  obtain ⟨S,Q,W,H,j,le,pre,tr,en⟩ := s
  have rd : ReadLog L f (Q++W) := by
    intro v e a
    obtain ⟨b,x,y,k,m,o⟩ := en v e a
    rw [← k] at b o
    exact ⟨x,y,k,m,law.read x y b o⟩
  have a := (Flow.start law.parent).prune pre (rd.split.1.log h.ord)
  obtain ⟨l,b,m,_⟩ := trace_manual c h (fun e => ex.mass e.val) tr
    (u.pays ex (le.trans cnt)) a rd.split.2 law.skip nd (Z:=∅) (by simp)
    (fun e he => by simp at he)
  exact ⟨l,b.length ▸ b,m,by have := b.length; omega⟩

lemma chart_id (M : SimpleGraph V) : Chart M id M none :=
  ⟨injective_id,fun _ _ h _ => h,fun _ _ h => ⟨_,rfl,h⟩⟩

@[simp] lemma lift_id (A : List (Sym2 V)) : lift id A = A.toFinset := by
  simp [lift]

@[simp] lemma across_id {D M : SimpleGraph V} (e : Live D M) :
    across id e = e.val := by simp [across]

lemma row_id {D : SimpleGraph V} {z : V → V} {A : List (Sym2 V)}
    (h : Tree.Directed L (D.deleteEdges {e | e ∈ A}) z) :
    RowMap L D M id A z :=
  ⟨fun _ _ a => ⟨_,rfl,deleteEdges_le _ (h.adj a)⟩,
    fun _ _ a b => ((deleteEdges_adj ..).mp (h.adj b)).2 a,
    fun _ _ a b => h.of_path a b⟩

lemma Limits.delete (u : Limits D R μ q N δ g₀ k a₀ b₀ α β)
    {E : SimpleGraph W} (le : E ≤ D) (sub : R ≤ E) :
    Limits E R μ q N δ g₀ k a₀ b₀ α β := by
  refine ⟨u.hn,u.hd,u.hs,sub,u.mt,(rank_mono le).trans_lt u.rank,u.cap,?_⟩
  intro i hi
  obtain ⟨x,y,z,t,f,d⟩ := u.prof i hi
  exact ⟨x,y,z,t,f,scale_sub d le⟩

end Replay

end
end CoulombR3.Section3.Coordinates

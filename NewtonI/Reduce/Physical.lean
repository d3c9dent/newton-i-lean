import NewtonI.Sync.Graph
import CoulombR3.Section2.ReducePaper

/- Adapted from CoulombR3.Section2.ReducePhysical and ReducePaper.
Only the graph construction is shared. Fusion, weight floors, quantiles
and neighbour comparisons are supplied by Newtonian physical trials. -/
open Filter SimpleGraph Set
open scoped Classical Sym2
namespace NewtonI.Forest
open CoulombR3.Section1 CoulombR3.Section2 Physical Timing
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3500
variable {Z : Cover.Family} (R : Trial Z)

lemma shared {i j k : Fin Z.n} (a : i ≠ j) (b : j ≠ k) (ne : s(j,k) ≠ s(i,j)) :
    R.G.adj (R.label s(i,j)) (R.label s(j,k)) := by
  rw [R.adj,Trial.label,Trial.label,edge_pair R.thre a,edge_pair R.thre b]
  apply Edge.adj_iff.mpr
  refine ⟨?_,j,Edge.second a,Edge.first b⟩
  intro h
  exact ne ((key_make b).symm.trans ((congrArg key h.symm).trans (key_make a)))

theorem physical_selected {m g : ℕ} (s : R.Stopped)
    {D : SimpleGraph (Fin Z.n)} (H : ConnStampedSubgraph D (Fin m))
    (F : Finset (Sym2 (Fin Z.n))) (rank : stampedRank F H.1 < g)
    (M : SimpleGraph H.1.sub.verts) (sub : M ≤ H.1.sub.coe)
    (fuse : ∀ u v, M.Adj u v →
      R.G.fuse R.L (R.label s(u.val,v.val)))
    (o : Option H.1.sub.verts) (a b : ℕ → ℝ) :
    let w := R.eventW
    let W := w ∘ embedEdge H.1.sub
    let G := H.1.sub.coe
    Matching M ∧ Peak G M W ∧ (∀ e ∈ M.edgeSet, R.N^(2*R.L.lam) < W e) ∧
    ∃ L, Output G M W o a b 0 L ∧ L.Nodup ∧ L.length < 2*g ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧ (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges G L).IsTree := by
  intro w W G
  have lt : 1/3-R.L.rho/2 < 1/3-5*R.L.nu := by
    unfold LocalTestParams.rho LocalTestParams.sigma
    linarith [R.L.hnu_lt,R.L.hlam_pos]
  have heavy (u v) (h : M.Adj u v) : R.N^(1/3-5*R.L.nu) ≤ W s(u,v) :=
    ((R.proposition_local s).fusion _ (fuse u v h)).2.1
  have peak : Peak G M W := by
    intro u v h x vx ne
    have ij : u.val ≠ v.val := fun eq => h.ne (Subtype.ext eq)
    have jk : v.val ≠ x.val := fun eq => vx.ne (Subtype.ext eq)
    have adj := shared R ij jk (fun eq => ne (embed_inj H.1.sub eq))
    exact (((R.proposition_local s).fusion _ (fuse u v h)).2.2.2.2.2.2 _ adj).trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt R.G.N_one lt).trans_le (heavy u v h))
  have mt : Matching M := by
    intro u v x h a
    by_contra ne
    have q := peak v u h.symm x (sub a) (by simp; grind)
    have r := peak x u a.symm v (sub h) (by simp; grind)
    rw [show s(v,u) = s(u,v) from Sym2.eq_swap] at q
    rw [show s(x,u) = s(u,x) from Sym2.eq_swap] at r
    exact q.not_ge r.le
  refine ⟨mt,peak,?_,(selected H F rank M sub mt w peak o a b 0).2.2⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro h
    have l := R.L.hlam_lt
    norm_num at l
    exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one
      (by linarith [R.L.hnu_lt] : 2*R.L.lam < 1/3-5*R.L.nu)).trans_le (heavy u v h)

end
end NewtonI.Forest

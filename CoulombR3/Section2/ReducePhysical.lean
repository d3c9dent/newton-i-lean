import CoulombR3.Section2.ReduceInternal
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open CoulombR3.Section1 MeasureTheory Sync
namespace Blocks
variable {n : ℕ} {P : GroupSystem n}

lemma shared (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) {i j k : Fin n}
    (a : i ≠ j) (b : j ≠ k) (ne : s(j,k) ≠ s(i,j)) :
    (labels hn hc s(i,j)).Adj (labels hn hc s(j,k)) := by
  have x := labels_spec hn hc s(i,j) (by simpa using a)
  have y := labels_spec hn hc s(j,k) (by simpa using b)
  constructor
  · intro eq; rw [eq,y] at x; exact ne x
  rcases Sym2.eq_iff.mp x with ⟨_,v⟩|⟨v,_⟩ <;>
    rcases Sym2.eq_iff.mp y with ⟨u,_⟩|⟨_,u⟩ <;> grind

theorem physical_selected {m g : ℕ} {B : ExtendedBackground} {p : LocalTestParams}
    {A ε C d : ℝ} (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (np : 1 < P.N)
    (localData : PhysicalLocalConclusion P B p A ε C d)
    {D : SimpleGraph (Fin n)} (H : ConnStampedSubgraph D (Fin m))
    (F : Finset (Sym2 (Fin n))) (rank : stampedRank F H.1 < g)
    (M : SimpleGraph H.1.sub.verts) (sub : M ≤ H.1.sub.coe)
    (fuse : ∀ u v, M.Adj u v →
      (labels hn hc s(u.val,v.val)).initialScale ≤ P.N^(-(1/3:ℝ)+p.nu))
    (o : Option H.1.sub.verts) (a b : ℕ → ℝ) :
    let w := fun e => mass B.T B.Tbar A (labels hn hc e)
    let W := w ∘ embedEdge H.1.sub
    let G := H.1.sub.coe
    Matching M ∧ Peak G M W ∧ (∀ e ∈ M.edgeSet, P.N^(2*p.lam) < W e) ∧
    ∃ L, Output G M W o a b 0 L ∧ L.Nodup ∧ L.length < 2*g ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧ (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges G L).IsTree := by
  intro w W G
  have lt : 1/3-p.rho/2 < 1/3-5*p.nu := by
    unfold LocalTestParams.rho LocalTestParams.sigma
    linarith [p.hnu_lt,p.hlam_pos]
  have heavy (u v) (h : M.Adj u v) : P.N^(1/3-5*p.nu) ≤ W s(u,v) :=
    (localData.fusion _ (fuse u v h)).2.1
  have peak : Peak G M W := by
    intro u v h x vx ne
    have ij : u.val ≠ v.val := fun eq => h.ne (Subtype.ext eq)
    have jk : v.val ≠ x.val := fun eq => vx.ne (Subtype.ext eq)
    have adj := shared hn hc ij jk (fun eq => ne (embed_inj H.1.sub eq))
    exact ((localData.fusion _ (fuse u v h)).2.2.2.2.2 _ adj).trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt np lt).trans_le (heavy u v h))
  have mt : Matching M := by
    intro u v x h a
    by_contra ne
    have q := peak v u h.symm x (sub a) (by simp [Sym2.eq_iff]; grind)
    have r := peak x u a.symm v (sub h) (by simp [Sym2.eq_iff]; grind)
    rw [show s(v,u) = s(u,v) from Sym2.eq_swap] at q
    rw [show s(x,u) = s(u,x) from Sym2.eq_swap] at r
    exact q.not_ge r.le
  refine ⟨mt,peak,?_,(selected H F rank M sub mt w peak o a b 0).2.2⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro h
    have l := p.hlam_lt
    norm_num at l
    exact (Real.rpow_lt_rpow_of_exponent_lt np
      (by linarith [p.hnu_lt] : 2*p.lam < 1/3-5*p.nu)).trans_le (heavy u v h)
end Blocks

end
end CoulombR3.Section2.Reduction



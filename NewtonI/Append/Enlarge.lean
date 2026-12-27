import NewtonI.Append.Pairs

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Append
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {u v x y : V} {e f : Sym2 V} {n m j R : ℕ}
variable {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ} {M C : ℝ}
variable {D H J : Support V} {F : Finset (Sym2 V)}
local notation "rk" => CoulombR3.Section3.exteriorRank

variable {Z : ℝ} {high : Prop}
variable (P : Pairs H F M Z w) (L : Prices M Z w wl)
include P L

/-- One prescribed pair suffices unless it leaves the rank zero on a
positive-jump return. In that case two distinct prescribed pairs are available. -/
theorem enlarge (hc : D.Connected) (hd : Disjoint H.edgeSet D.edgeSet)
    (ht : (H.verts ∩ D.verts).Nonempty)
    (hi : high → 1 < rk F D + (H.verts ∩ D.verts).ncard) :
    ∃ J, Grown H D J F Z M C high w wl := by
  obtain ⟨u,hu,hv⟩ := ht
  obtain ⟨v,ha⟩ := P.covers _ hu
  let J : Support V := D ⊔ (⊤ : SimpleGraph V).subgraphOfAdj (H.adj_sub ha)
  have na : s(u,v) ∉ D.edgeSet := Set.disjoint_left.mp hd ha
  have ea : J.edgeSet = insert s(u,v) D.edgeSet := touch_edges29 _ _
  have hq : rk F J = rk F D + if v ∈ D.verts then 1 else 0 :=
    graft_rank hc hv (H.adj_sub ha) na (P.free ha)
  by_cases h : high ∧ rk F J = 0
  · have hnot : v ∉ D.verts := by intro hx; rw [ite_eq_left hx] at hq; omega
    rw [ite_eq_right hnot] at hq
    have hr := hi h.1
    have hsub : ¬ H.verts ∩ D.verts ⊆ {u} := by
      intro hs
      have hle := Set.ncard_le_ncard hs (Set.toFinite _)
      rw [Set.ncard_singleton] at hle
      omega
    obtain ⟨x,⟨hx,hx'⟩,ne⟩ := Set.not_subset.mp hsub
    obtain ⟨y,hb⟩ := P.covers _ hx
    have hn : s(x,y) ≠ s(u,v) := by
      intro eq
      have p := Sym2.mem_mk_left x y
      rw [eq,Sym2.mem_iff] at p
      exact p.elim (fun e => ne e) (fun e => hnot (e ▸ hx'))
    exact double P L hc hd ha hb hn hv hx'
  refine ⟨J,touch_conn29 _ hc hv _,?_,?_,?_,?_⟩
  · rw [ea]
    ext z
    simp only [Set.mem_sdiff,mem_insert_iff]
    have a : s(u,v) ∈ H.edgeSet := ha
    have nz : z ∈ D.edgeSet → z ∉ H.edgeSet := fun hz => Set.disjoint_left.mp hd.symm hz
    grind
  · rw [ea,Set.ncard_insert_of_notMem na]
    omega
  · split at hq <;> omega
  · rw [reward,ite_eq_right h]
    exact (one_edge P L ha hv na).trans (monotone L.nn (by linarith))

end
end NewtonI.Append

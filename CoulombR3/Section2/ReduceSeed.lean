import CoulombR3.Section2.ReduceLocal
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync MeasureTheory CoulombR3.Section1

def Seed (N : ℝ) (w : Sym2 V → ℝ) (k : ℕ) (I : G.Subgraph) :=
  I.Connected ∧ (∀ e ∈ I.edgeSet, 0 < w e) ∧ I.edgeSet.ncard ≤ k+2 ∧ loss N w I ≤ 6/5

theorem from_cycle {N a b ε : ℝ} {k kmax : ℕ} {q : Sym2 V → ℝ → ℝ}
    {w : Sym2 V → ℝ} (hn : 1 < N) (ha : 0 < a) (hb : 0 < b)
    (hak : a*k ≤ 1/100) (hk : k ≤ kmax)
    (occ : Test (· ≤ ·) G q w k (N^(-a)) (N^b) ε) :
    ∃ I : G.Subgraph, Seed N w kmax I ∧
      ∃ C, loopSet G C ∧ (↑C : Set _) ⊆ I.edgeSet ∧
        ∃ h : C.Nonempty, ε ≤ cycleSpan q C h * cycleMinWeight w C h := by
  have np := zero_lt_one.trans hn
  have build (J : G.Subgraph) (c : J.Connected) (sz : J.edgeSet.ncard ≤ k)
      (lo : ∀ e ∈ J.edgeSet, N^(-a) ≤ w e) : Seed N w kmax J :=
    ⟨c,fun e h => (Real.rpow_pos_of_pos np _).trans_le (lo e h),by omega,
      cycle_loss hn ha.le hak sz lo⟩
  obtain ⟨C,loop,ne,span,h⟩ := occ
  rcases h with ⟨sz,large⟩|⟨H,c,sz,_,sub,lo⟩
  · obtain ⟨x,p,cyc,rfl⟩ := loop
    have eq : (↑p.edges.toFinset : Set _) = p.toSubgraph.edgeSet := by
      ext; simp [Walk.edgeSet]
    refine ⟨p.toSubgraph,build _ p.toSubgraph_connected ?_ ?_,_,⟨x,p,cyc,rfl⟩,eq.le,ne,span⟩
    · rw [← eq,Set.ncard_coe_finset]; exact sz
    · intro e he
      exact (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith : -a ≤ b)).trans (large e (eq.ge he))
  · exact ⟨H,build H c sz lo,C,loop,sub,ne,span⟩

variable {n : ℕ} {P : GroupSystem n}

lemma local_graph (e f : LocalEdge P) (adj : e.Adj f) :
    ∃ I : (⊤ : SimpleGraph (Fin n)).Subgraph, I.Connected ∧
      edges I = {s(e.left,e.right),s(f.left,f.right)} := by
  let D : SimpleGraph (Fin n) := ⊤
  have h (i : LocalEdge P) : D.Adj i.left i.right := i.property.1.ne
  let U := D.subgraphOfAdj (h e)
  let W := D.subgraphOfAdj (h f)
  have both : (U ⊓ W).verts.Nonempty := by
    rcases adj.2 with a|a|a|a
    · exact ⟨e.left,by simp [U],by simp [W,a]⟩
    · exact ⟨e.left,by simp [U],by simp [W,a]⟩
    · exact ⟨e.right,by simp [U],by simp [W,a]⟩
    · exact ⟨e.right,by simp [U],by simp [W,a]⟩
  exact ⟨U ⊔ W,Subgraph.connected_sup (Subgraph.subgraphOfAdj_connected (h e)).preconnected
    (Subgraph.subgraphOfAdj_connected (h f)).preconnected both,by
      have ue : U.edgeSet = {s(e.left,e.right)} := SimpleGraph.edgeSet_subgraphOfAdj _
      have we : W.edgeSet = {s(f.left,f.right)} := SimpleGraph.edgeSet_subgraphOfAdj _
      ext; simp [edges,ue,we,or_comm]⟩

lemma labels_inverse (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (e : LocalEdge P) :
    labels hn hc s(e.left,e.right) = e := by
  let f := labels hn hc s(e.left,e.right)
  have eq : s(f.left,f.right) = s(e.left,e.right) :=
    labels_spec hn hc _ (by simp; exact e.property.1.ne)
  rcases Sym2.eq_iff.mp eq with ⟨l,r⟩|⟨l,r⟩
  · exact Subtype.ext (Prod.ext l r)
  · have h : f.left < f.right := f.property.1
    rw [l,r] at h
    exact False.elim (e.property.1.not_gt h)

theorem from_local {B : VlasovBackground} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B n Ω} {ω : Ω} {s : ℝ}
    (hP : IsPhysicalSystem B S ω s P)
    (state : ∀ i, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    {t A β : ℝ} (ht : 0 < t) (ha : 0 < A) (hn : 3 ≤ n)
    (log : A*(2*B.C0+1)^2*Real.log P.N ≤ P.N^(1/5:ℝ))
    {D : SimpleGraph (Fin n)}
    (groups : ∀ U : Finset (Fin n), IsUnionOfOneOrTwoStrongComponents D U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (p : LocalTestParams) (e f : LocalEdge P) (hit : LocalHit p B.T t A e f)
    (adj : e.Adj f) (k : ℕ) :
    let w := fun i => mass B.T t A (labels hn hP.2.2.2.2.2.2.1 i)
    ∃ I : (⊤ : SimpleGraph (Fin n)).Subgraph, Seed P.N w k I ∧
      edges I = {s(e.left,e.right),s(f.left,f.right)} := by
  intro w
  obtain ⟨I,c,two⟩ := local_graph e f adj
  have n3 : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hn
  have np := P.hN
  refine ⟨I,⟨c,fun i _ => (Real.rpow_pos_of_pos np _).trans_le
    (floor_mass hP state ht ha n3 log _),?_,?_⟩,two⟩
  · rw [← card_edges,two]
    exact (Finset.card_insert_le ..).trans (by simp)
  · exact physical_loss hP state ht ha hn log groups p e f hit w
      (fun i => by unfold w; rw [labels_inverse]) I two

theorem grow_of_control {K : ℕ} (hk : 10 ≤ K) {δ δ' : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10) (k : ℕ)
    {η b α : ℝ} (ht : 0 < η) (hb : 0 < b) (ha : 0 < α) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    α < 1/10^7*((g:ℝ)+1)^(-4:ℤ) →
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type} [Fintype V] {G : SimpleGraph V} (F : Finset (Sym2 V)) {M : ℝ}, 1 ≤ M →
    ∀ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    (∀ j ≤ R, rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
    ∀ I : G.Subgraph, Seed N w k I →
    ∃ A, Ended N η α b w g k I A ∧ seedRank29 F A < g ∧
      N^(-(2:ℝ)) ≤ capFactor M w A * ∏ e ∈ edges A, w e := by
  intro g R small
  filter_upwards [stops_of_control hk hd hd' hu (lim g k η)] with B h
  intro c hc
  filter_upwards [h c hc,eventually_gt_atTop (1:ℝ)] with N st hn
  intro V _ G F M hm w hw m wl hp hs ctrl I seed
  exact lemma_2_11_grow hn hm ha hb ht small (st F hm w hw wl hp hs ctrl)
    seed.1 seed.2.1 seed.2.2.1 seed.2.2.2

end
end CoulombR3.Section2.Reduction




import CoulombR3.Section2.ReduceChain
import CoulombR3.Section2.ReduceCost
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

set_option maxHeartbeats 1500000
def Stops (F : Finset (Sym2 V)) (G : SimpleGraph V) (N : ℝ) (w : Sym2 V → ℝ)
    (g lim : ℕ) : Prop :=
  ∀ A : G.Subgraph, A.Connected → (∀ e ∈ A.edgeSet, 0 < w e) →
    A.edgeSet.ncard ≤ lim → loss N w A < 3/2 →
    seedRank29 F A < g ∧ ∀ T : G.Subgraph, T ≤ A → T.coe.IsTree →
      ∀ E : Finset (Sym2 V), E ⊆ edges T → ∀ η : ℝ, (∀ e ∈ E, N^η ≤ w e) →
        (E.card:ℝ)*η < 100

theorem stops_of_control {K : ℕ} (hk : 10 ≤ K) {δ δ' : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10) (lim : ℕ) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type} [Fintype V] {G : SimpleGraph V} (F : Finset (Sym2 V)) {M : ℝ}, 1 ≤ M →
    ∀ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    (∀ j ≤ R, rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
    Stops F G N w g lim := by
  intro g R
  have du := hd'.trans hu
  obtain ⟨kg,_,gr⟩ := rank_range29 hk hd du
  change K < g at kg
  change 4*g ≤ R at gr
  have anti : StrictAnti (rankThreshold K δ) := strictAnti_nat_of_succ_lt
    fun j => sub_pos.mp (rank_step29 hk hd du j).1
  filter_upwards [small_tree29 hk hd du hd' lim,eventually_gt_atTop (0:ℝ),
    large_square29 (show (0:ℝ)<1/2 by norm_num) (8*(lim:ℝ)^2)] with B tree bp big
  intro c cp
  filter_upwards [tree c cp,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (large_square29 (show (0:ℝ)<1/2*c^2 by positivity) (2*(lim:ℝ)^2))] with N tr hn ln
  intro V _ G F M hm w hw m wl hp hs ctrl A ca pos sz neg
  constructor
  · by_contra! hi
    obtain ⟨x,hx⟩ := ca.nonempty
    have sub : G.singletonSubgraph x ≤ A := by simpa using hx
    have lo : seedRank29 F (G.singletonSubgraph x) ≤ g+1 := by
      simp [seedRank29,mark29]
    obtain ⟨H,sub,con,l,u⟩ := intermediate F ca Subgraph.singletonSubgraph_connected sub lo hi
    have vv : H.verts.ncard ≤ H.edgeSet.ncard+1 := by
      have r := con.coe.card_vert_le_card_edgeSet_add_one
      simpa only [Nat.card_coe_set_eq,coe_edgeSet_ncard] using r
    have eq : H.edgeSet.ncard+1+(H.edgeSet ∩ (F : Set _)).ncard-H.verts.ncard = seedRank29 F H := by
      unfold seedRank29 mark29
      rw [Nat.card_coe_set_eq]
      omega
    have lower := grow_rule_out_rank_stop F hm cp bp hn w hw wl hp hs H con
      (fun e he => pos e (Subgraph.edgeSet_mono sub he)) ((loss_mono N w sub).trans neg.le)
      lim ((Set.ncard_le_ncard (Subgraph.edgeSet_mono sub)).trans sz) big ln _ eq
    have upper := ctrl (seedRank29 F H) (by omega)
    have bad : -(2:ℝ) ≤ rankThreshold K δ (seedRank29 F H) :=
      le_of_not_gt fun h => (not_lt_of_ge (lower.trans upper)) (Real.rpow_lt_rpow_of_exponent_lt hn h)
    have small : rankThreshold K δ g ≤ -30 := (first_spec _ _ _).1
    linarith [anti.antitone l]
  · intro T sub t E he η hη
    by_contra! h
    have upper := tr F (zero_lt_one.trans_le hm) w hw wl hp hs ctrl T
      (Subgraph.connected_iff'.mpr t.connected) t.isAcyclic
      ((Set.ncard_le_ncard (Subgraph.edgeSet_mono sub)).trans sz)
    refine (not_lt_of_ge upper) (grow_rule_out_vertex_stop hn (by linarith) w T
      (fun e ht => pos e (Subgraph.edgeSet_mono sub ht)) E he hη h ?_)
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset.trans (mono_edges sub)) (fun e _ _ => negContrib_nonneg N w e)) neg

end
end CoulombR3.Section2.Reduction



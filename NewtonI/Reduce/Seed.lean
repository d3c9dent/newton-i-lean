import NewtonI.Sync.First
import CoulombR3.Section2.ReduceSeed

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section2.Reduction
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

lemma radius_scale : 2*A.M ≤ R.C := by
  have hm : 0 ≤ 2*A.M := by linarith [A.mass]
  have h₁ : 1 ≤ 2*(6+2*A.H) := by linarith [A.field.nn]
  have h₂ : 2*A.M ≤ 2*(6+2*A.H)*(2*A.M) := le_mul_of_one_le_left hm h₁
  rw [mul_assoc] at h₂
  exact h₂.trans ((le_mul_of_one_le_right (hm.trans h₂) (R.scale ▸ A.b1)).trans R.ready.passage)

lemma minimum_weight (e : Edge A.n) : R.N^(-(6/5:ℝ)) ≤ R.G.w e := by
  let P := R.G.path e
  have hr := P.rad _ P.zero
  have hq := P.QQ
  have hn := R.nn
  have hc := R.pos_C
  have h₁ : P.r 0 ≤ R.C := (R.P.bounds R.init e.l e.r).1.trans R.radius_scale
  have h₂ : P.Q ≤ 1 := P.scale_upper _ P.zero
  have h₃ : P.Z ≤ R.C :=
    (mul_le_of_le_one_left (zero_le_one.trans P.LL.le) P.cost_one).trans R.ready.log
  have h₄ : P.r 0^2 * P.Q^2 * P.Z ≤ R.N^(1/5:ℝ) := by
    have hu : R.C^3 ≤ R.K := by
      simpa only [one_mul] using Local.Edges.common_le R.unit_C (show 3 ≤ 13 by decide)
        (show (1:ℝ) ≤ 288 by norm_num)
    apply le_trans _ (hu.trans (R.ready.common.trans
      (Real.rpow_le_rpow_of_exponent_le R.one (by linarith [R.sync_small.1]))))
    apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hr.le h₁ 2)
      (pow_le_pow_left₀ hq.le h₂ 2) (sq_nonneg _) (sq_nonneg _)) h₃ P.ZZ.le
      (by positivity)).trans_eq
    ring
  apply le_trans _ (R.G.extra e).start_le
  change _ ≤ (R.N⁻¹/(P.r 0^2*P.Q^2))/P.Z
  rw [div_div,le_div_iff₀ (by have := P.ZZ;positivity)]
  apply (mul_le_mul_of_nonneg_left h₄ (Real.rpow_pos_of_pos R.nn _).le).trans_eq
  rw [← Real.rpow_add R.nn,show -(6/5:ℝ)+1/5 = -1 by norm_num,Real.rpow_neg_one]

lemma local_graph (adj : e.Adj f) :
    ∃ I : (⊤ : SimpleGraph (Fin A.n)).Subgraph, I.Connected ∧ edges I = {key e,key f} := by
  let D : SimpleGraph (Fin A.n) := ⊤
  have h (i : Edge A.n) : D.Adj i.l i.r := i.ne
  let U := D.subgraphOfAdj (h e)
  let W := D.subgraphOfAdj (h f)
  have both : (U ⊓ W).verts.Nonempty := by
    rcases Edge.adj_iff.mp adj with ⟨_,i,hi,hf⟩
    exact ⟨i,by simpa [U,Edge.touch] using hi,by simpa [W,Edge.touch] using hf⟩
  exact ⟨U ⊔ W,SimpleGraph.Subgraph.connected_sup
    (SimpleGraph.Subgraph.subgraphOfAdj_connected (h e)).preconnected
    (SimpleGraph.Subgraph.subgraphOfAdj_connected (h f)).preconnected both,by
      have ue : U.edgeSet = {key e} := SimpleGraph.edgeSet_subgraphOfAdj _
      have we : W.edgeSet = {key f} := SimpleGraph.edgeSet_subgraphOfAdj _
      ext; simp [edges,ue,we,or_comm]⟩

lemma from_local (adj : e.Adj f) (hit : R.localHit e f) (k : ℕ) :
    ∃ I : (⊤ : SimpleGraph (Fin A.n)).Subgraph, Seed R.N R.eventW k I ∧
      edges I = {key e,key f} := by
  obtain ⟨I,hc,he⟩ := local_graph adj
  refine ⟨I,⟨hc,fun l _ => R.event_pos l,?_,?_⟩,he⟩
  · rw [← card_edges,he]
    exact (Finset.card_insert_le ..).trans (by simp)
  have h (e : Edge A.n) : R.eventW (key e) = R.G.w e := by simp only [eventW,label,edge_key]
  refine pair_loss R.G.N_one R.eventW (key e) (key f) ?_ ?_ ?_ (by ext x; rw [he]; simp)
  · rw [h]; exact R.minimum_weight e
  · rw [h]; exact R.minimum_weight f
  · rw [h,h]; exact R.local_large hit

lemma from_cycle (ha : 0 < a) (hb : 0 < b) {m : ℕ} (hc : a*m ≤ 1/100) (hk : m ≤ k)
    (occ : Sync.Test (· ≤ ·) ⊤ R.eventQ R.eventW m (R.N^(-a)) (R.N^b) (R.N^(-2*a))) :
    ∃ I : (⊤ : SimpleGraph (Fin A.n)).Subgraph, Seed R.N R.eventW k I ∧
      ∃ S, Sync.loopSet ⊤ S ∧ (↑S : Set _) ⊆ I.edgeSet ∧
        ∃ h : S.Nonempty, R.N^(-2*a) ≤ R.span S * cycleMinWeight R.eventW S h := by
  obtain ⟨I,hi,S,hs,ht,h,hv⟩ := Reduction.from_cycle R.G.N_one ha hb hc hk occ
  exact ⟨I,hi,S,hs,ht,h,by rw [span,Sync.span_diam _ R.event_mono S h]; exact hv⟩

end
end NewtonI.Physical.Trial

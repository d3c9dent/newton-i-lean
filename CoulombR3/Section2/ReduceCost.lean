import CoulombR3.Section2.Reduce
import CoulombR3.Section2.DominantTrees
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

def edges (A : G.Subgraph) := (Set.toFinite A.edgeSet).toFinset
def loss (N : ℝ) (w : Sym2 V → ℝ) (A : G.Subgraph) :=
  ∑ e ∈ edges A, negContrib N w e

lemma card_edges (A : G.Subgraph) : (edges A).card = A.edgeSet.ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

lemma mono_edges (s : J ≤ A) : edges J ⊆ edges A := by
  intro e he
  exact (Set.Finite.mem_toFinset _).mpr (Subgraph.edgeSet_mono s ((Set.Finite.mem_toFinset _).mp he))

lemma loss_mono (N : ℝ) (w : Sym2 V → ℝ) (s : J ≤ A) : loss N w J ≤ loss N w A :=
  Finset.sum_le_sum_of_subset_of_nonneg (mono_edges s) fun e _ _ => negContrib_nonneg N w e

lemma neg_le {N a : ℝ} (hn : 1 < N) (ha : 0 ≤ a) {w : Sym2 V → ℝ} {e : Sym2 V}
    (h : N^(-a) ≤ w e) : negContrib N w e ≤ a := by
  have np := zero_lt_one.trans hn
  have l := Real.log_le_log (Real.rpow_pos_of_pos np _) h
  rw [Real.log_rpow np] at l
  apply max_le ha
  rw [_root_.neg_le,le_div_iff₀ (Real.log_pos hn)]
  exact l

lemma sparse_loss {N a : ℝ} (hn : 1 < N) (ha : 0 ≤ a) {w : Sym2 V → ℝ}
    (E : Finset (Sym2 V)) (lo : ∀ e ∈ E, N^(-a) ≤ w e) {m : ℕ}
    (num : (E.filter (fun e => w e < 1)).card ≤ m) :
    ∑ e ∈ E, negContrib N w e ≤ m*a := by
  let S := E.filter (fun e => w e < 1)
  rw [← Finset.sum_subset (show S ⊆ E from Finset.filter_subset _ _) (by
    intro e he hs
    have u : 1 ≤ w e := le_of_not_gt fun h => hs (Finset.mem_filter.mpr ⟨he,h⟩)
    exact le_antisymm (neg_le hn le_rfl (by simpa using u)) (negContrib_nonneg N w e))]
  calc
    _ ≤ ∑ _e ∈ S, a := Finset.sum_le_sum fun e he => neg_le hn ha (lo e (Finset.mem_filter.mp he).1)
    _ = (S.card:ℝ)*a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast num) ha

theorem cycle_loss {N a : ℝ} (hn : 1 < N) (ha : 0 ≤ a) {w : Sym2 V → ℝ}
    {k : ℕ} (ak : a*k ≤ 1/100) (sz : A.edgeSet.ncard ≤ k)
    (lo : ∀ e ∈ A.edgeSet, N^(-a) ≤ w e) : loss N w A ≤ 6/5 := by
  have b := sparse_loss hn ha (w:=w) (edges A)
    (fun e he => lo e (by simpa [edges] using he)) (m:=k)
    ((Finset.card_filter_le ..).trans ((card_edges A).le.trans sz))
  unfold loss
  linarith

end
end CoulombR3.Section2.Reduction



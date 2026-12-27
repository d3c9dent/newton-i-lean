import NewtonI.Append.Pairs
import NewtonI.Outside.Setup
import NewtonI.Outreach.Active
import NewtonI.Branches.Local
import NewtonI.Sync.Lags

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Append
set_option maxRecDepth 3600
variable {A : Cover.Family} (R : Trial A)
variable {P : Ranks} {H : (Complete A.n).Subgraph} {ε δtree : ℝ}

/-- Deep measured set of `p:outside` case (2): disjoint prescribed pairs,
each with large incident scale and θ ≥ 1. -/
structure DeepSet (H : (Complete A.n).Subgraph) : Prop where
  covers : pairGraph H
  matching : ∀ i ∈ H.verts, ∀ j k, H.Adj i j → H.Adj i k → j = k
  highQ : ∀ ⦃i j⦄, H.Adj i j → R.N^(-R.q.c) ≤ R.G.Q (R.label s(i,j))
  theta : ∀ ⦃i j⦄, H.Adj i j → 1 ≤ R.G.θ (R.label s(i,j))

lemma deep_high (s : R.Stopped) (a : R.traceSize) (hc : R.q.c ≤ 1/10)
    (h : R.DeepSet H) {i j : Fin A.n} (ha : H.Adj i j) :
    R.N^(1-2*R.q.c) ≤ boostC A * Real.log R.N * R.eventW s(i,j) := by
  have hne : i ≠ j := (H.adj_sub ha).ne
  have hq : R.N^(-R.q.c) ≤ R.G.Q (Edge.make hne) := by
    simpa [label, edge_pair R.thre hne] using h.highQ ha
  have hh : 1 ≤ R.G.θ (Edge.make hne) := by
    simpa [label, edge_pair R.thre hne] using h.theta ha
  have := R.fast_mass s a hc hq hh
  rwa [eventW, label, edge_pair R.thre hne]

lemma deep_free (s : R.Stopped) (a : R.traceSize) (hc : R.q.c ≤ 1/10)
    (hν : P.ν = R.L.nu) (h : R.DeepSet H) {i j : Fin A.n} (ha : H.Adj i j) :
    s(i,j) ∉ R.marked P.ν := by
  have hne : i ≠ j := (H.adj_sub ha).ne
  intro hm
  have hq : R.G.Q (R.label s(i,j)) ≤ R.N^(-(1/3:ℝ)+P.ν) :=
    (Finset.mem_filter.mp hm).2.2
  have hle : R.N^(-R.q.c) ≤ R.N^(-(1/3:ℝ)+R.L.nu) := by
    rw [← hν]
    exact (h.highQ ha).trans hq
  have hlt : -(1/3:ℝ)+R.L.nu < -R.q.c := by
    have hn := R.L.hnu_lt
    have hl := R.L.hlam_lt
    norm_num at hn hl
    linarith
  exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one hlt).not_ge hle

lemma deep_adj {i j a b : Fin A.n} (hij : i ≠ j) (hab : a ≠ b)
    (hai : a = i ∨ a = j) (hne : s(a,b) ≠ s(i,j)) :
    (Edge.make hij).Adj (Edge.make hab) := by
  rcases hai with hai | hai
  · subst a
    exact Edge.adjacent hij hab (fun h => hne (by rw [h]))
  · subst a
    have hne' : s(j,b) ≠ s(j,i) := by
      intro eq
      exact hne (eq.trans Sym2.eq_swap)
    have := Edge.adjacent hij.symm hab (fun h => hne' (by rw [h]))
    rwa [Edge.flip hij] at this

lemma deep_low (s : R.Stopped) (tr : R.traceSize) (hc : R.q.c ≤ 1/10)
    (htree : R.smallTrees 2 R.L.deltaStar)
    (hζ : boostC A * Real.log R.N ≤ R.N^(P.ζ - R.L.deltaStar - 2*R.q.c))
    (h : R.DeepSet H) {i j a b : Fin A.n}
    (ha : H.Adj i j) (hai : a = i ∨ a = j) (hab : a ≠ b)
    (hne : s(a,b) ≠ s(i,j)) :
    R.eventW s(a,b) ≤ R.N^P.ζ := by
  have hij : i ≠ j := (H.adj_sub ha).ne
  have he : R.G.adj (R.label s(i,j)) (R.label s(a,b)) := by
    rw [R.adj, label, edge_pair R.thre hij, label, edge_pair R.thre hab]
    exact deep_adj hij hab hai hne
  have hprod := R.adjacent_of_small htree le_rfl (by norm_num)
    (R.label s(i,j)) (R.label s(a,b)) he
  have hmass := R.deep_high s tr hc h ha
  have hwpos : 0 < R.eventW s(i,j) := R.event_pos _
  have hdiv : R.eventW s(a,b) ≤
      R.N^(1+R.L.deltaStar) / R.eventW s(i,j) :=
    (le_div_iff₀ hwpos).2 (by
      change R.G.w (R.label s(a,b)) * R.G.w (R.label s(i,j)) ≤ _
      rwa [mul_comm])
  have hlog : 0 < Real.log R.N := log_pos_of_three_le R.P.sample
  have hden : 0 < boostC A * Real.log R.N := mul_pos (boost_pos A) hlog
  have hge : R.N^(1-2*R.q.c) / (boostC A * Real.log R.N) ≤ R.eventW s(i,j) :=
    (div_le_iff₀ hden).2 (by rwa [mul_comm (R.eventW s(i,j))])
  have hfrac : R.N^(1+R.L.deltaStar) / R.eventW s(i,j) ≤
      (boostC A * Real.log R.N) * R.N^(R.L.deltaStar + 2*R.q.c) := by
    have h1 := div_le_div_of_nonneg_left (Real.rpow_nonneg R.nn.le (1+R.L.deltaStar))
      (div_pos (Real.rpow_pos_of_pos R.nn _) hden) hge
    refine h1.trans_eq ?_
    rw [div_div_eq_mul_div, mul_comm (R.N^(1+R.L.deltaStar)), mul_div_assoc]
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_neg R.nn.le, ← Real.rpow_add R.nn]
    congr 1
    ring
  have hcap : (boostC A * Real.log R.N) * R.N^(R.L.deltaStar + 2*R.q.c) ≤
      R.N^P.ζ := by
    have := mul_le_mul_of_nonneg_right hζ
      (Real.rpow_nonneg R.nn.le (R.L.deltaStar + 2*R.q.c))
    refine this.trans_eq ?_
    rw [← Real.rpow_add R.nn]
    congr 1
    ring
  exact hdiv.trans (hfrac.trans hcap)

lemma deep_weight (hε : 2*R.q.c ≤ ε)
    (hboost : boostC A * Real.log R.N ≤ R.N^(ε - 2*R.q.c))
    (s : R.Stopped) (tr : R.traceSize) (hc : R.q.c ≤ 1/10)
    (h : R.DeepSet H) {i j : Fin A.n} (ha : H.Adj i j) :
    R.N^(1-ε) ≤ R.eventW s(i,j) := by
  have hmass := R.deep_high s tr hc h ha
  have hlog : 0 < Real.log R.N := log_pos_of_three_le R.P.sample
  have hden : 0 < boostC A * Real.log R.N := mul_pos (boost_pos A) hlog
  have hge : R.N^(1-2*R.q.c) / (boostC A * Real.log R.N) ≤ R.eventW s(i,j) :=
    (div_le_iff₀ hden).2 (by rwa [mul_comm (R.eventW s(i,j))])
  refine le_trans ?_ hge
  have hpow : R.N^(1-ε) * (boostC A * Real.log R.N) ≤ R.N^(1-2*R.q.c) := by
    have := mul_le_mul_of_nonneg_left hboost (Real.rpow_nonneg R.nn.le (1-ε))
    refine this.trans ?_
    rw [← Real.rpow_add R.nn]
    exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith)
  exact (le_div_iff₀ hden).2 hpow

/-- Adjacent weights of a two-edge tree are bounded by the small-tree
exponent `δtree`, without weakening to `deltaStar`. -/
lemma adjacent_prod_tree (htree : R.smallTrees 2 δtree)
    (e f : Edge A.n) (he : R.G.adj e f) :
    R.G.w e * R.G.w f ≤ R.N^(1 + δtree) := by
  obtain ⟨ne, i, hi, hf⟩ := Edge.adj_iff.mp (R.adj.mp he)
  obtain ⟨j, hj, eq⟩ := at_vertex hi
  obtain ⟨l, hl, eq'⟩ := at_vertex hf
  have nj : j ≠ l := by
    rintro rfl
    exact ne (eq.trans eq'.symm)
  have hc := R.star_tree htree (show i ∉ ({j, l} : Finset (Fin A.n)) by simp [hj, hl])
    ((Finset.card_pair nj).le)
  rw [Finset.prod_pair nj, w, w, Mask.value _ hj, Mask.value _ hl, ← eq, ← eq'] at hc
  exact hc

/-- Crossing weight at a deep vertex: the prescribed pair is heavy, and
the two-edge small tree bounds the product of adjacent weights. -/
lemma deep_cross_weight (s : R.Stopped) (tr : R.traceSize) (hc : R.q.c ≤ 1/10)
    (hε : 4 * R.q.c ≤ ε)
    (htree : R.smallTrees 2 δtree)
    (hδ : δtree ≤ 3 * ε / 2)
    (hboost : boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c))
    (h : R.DeepSet H) {i v : Fin A.n}
    (hi : i ∈ H.verts) (hv : v ∉ H.verts) :
    R.eventW s(i, v) ≤ R.N^(2 * ε) := by
  obtain ⟨j, hj⟩ := h.covers i hi
  have hij : i ≠ j := (H.adj_sub hj).ne
  have hiv : i ≠ v := fun eq => hv (eq ▸ hi)
  have hne : s(i, v) ≠ s(i, j) := by
    intro eq
    have : v = j := by
      rcases Sym2.eq_iff.mp eq with h'|h'
      · exact h'.2
      · exact (hiv h'.2.symm).elim
    exact hv (this ▸ hj.snd_mem)
  have hadj : R.G.adj (R.label s(i, j)) (R.label s(i, v)) := by
    rw [R.adj, label, edge_pair R.thre hij, label, edge_pair R.thre hiv]
    exact deep_adj hij hiv (Or.inl rfl) hne
  have hprod := R.adjacent_prod_tree htree _ _ hadj
  have hhigh := R.deep_weight (ε := ε / 2) (by linarith) hboost s tr hc h hj
  have hwpos : 0 < R.eventW s(i, j) := R.event_pos _
  have hdiv : R.eventW s(i, v) ≤
      R.N^(1 + δtree) / R.eventW s(i, j) :=
    (le_div_iff₀ hwpos).2 (by
      change R.G.w (R.label s(i, v)) * R.G.w (R.label s(i, j)) ≤ _
      rwa [mul_comm])
  have hpow : 0 < R.N^(1 - ε / 2) := Real.rpow_pos_of_pos R.nn _
  have hfrac : R.N^(1 + δtree) / R.eventW s(i, j) ≤
      R.N^(1 + δtree) / R.N^(1 - ε / 2) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg R.nn.le _) hpow hhigh
  have hsimp : R.N^(1 + δtree) / R.N^(1 - ε / 2) =
      R.N^(δtree + ε / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg R.nn.le, ← Real.rpow_add R.nn]
    congr 1
    ring
  refine (hdiv.trans hfrac).trans ?_
  rw [hsimp]
  exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith)

/-- The `N^{2ε}` crossing bound implies the `N^ζ` cap once `2ε < ζ`. -/
lemma deep_cross_cap (s : R.Stopped) (tr : R.traceSize) (hc : R.q.c ≤ 1/10)
    (hε : 4 * R.q.c ≤ ε)
    (htree : R.smallTrees 2 δtree)
    (hδ : δtree ≤ 3 * ε / 2)
    (hboost : boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c))
    (hζ : 2 * ε < P.ζ)
    (h : R.DeepSet H) {i v : Fin A.n}
    (hi : i ∈ H.verts) (hv : v ∉ H.verts) :
    R.eventW s(i, v) ≤ R.N^P.ζ :=
  (R.deep_cross_weight s tr hc hε htree hδ hboost h hi hv).trans
    (Real.rpow_le_rpow_of_exponent_le R.one hζ.le)

/-- Physical deep pairs satisfy the append witness of case (2). -/
theorem deep_pairs (s : R.Stopped) (tr : R.traceSize) (hc : R.q.c ≤ 1/10)
    (hν : P.ν = R.L.nu) (htree : R.smallTrees 2 R.L.deltaStar)
    (hε : 2*R.q.c ≤ ε)
    (hboost : boostC A * Real.log R.N ≤ R.N^(ε - 2*R.q.c))
    (hζ : boostC A * Real.log R.N ≤ R.N^(P.ζ - R.L.deltaStar - 2*R.q.c))
    (h : R.DeepSet H) :
    Append.Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW :=
  ⟨h.covers,
    fun {_ _} ha => R.deep_free s tr hc hν h ha,
    fun {_ _} ha => R.deep_weight hε hboost s tr hc h ha,
    fun {_ _ _ _} ha hai hab hne =>
      R.deep_low (P := P) s tr hc htree hζ h ha hai hab hne⟩

end
end NewtonI.Physical.Trial

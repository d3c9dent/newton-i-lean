import NewtonI.Diagonal.Proposition
import NewtonI.Diagonal.MarkAgree
import NewtonI.Diagonal.DeepTransfer
import NewtonI.Append.Sum
import NewtonI.Selection.Binary

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
open NewtonI.Append
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {P : Ranks} {H : (Complete A.n).Subgraph} {i j : Fin A.n}
variable {c B C α ε k T Lmass A₀ U ν d₀ Cdagger ξ δtree : ℝ}
open Cover Series

/-- The one-edge support of an exterior neighbour. -/
def starEdge (hij : i ≠ j) : (Complete A.n).Subgraph :=
  (Complete A.n).subgraphOfAdj hij

lemma starEdge_edge (hij : i ≠ j) :
    (starEdge (A := A) hij).edgeSet = {s(i, j)} :=
  edgeSet_subgraphOfAdj hij

lemma starEdge_connected (hij : i ≠ j) : (starEdge (A := A) hij).Connected :=
  Subgraph.subgraphOfAdj_connected hij

lemma starEdge_ncard (hij : i ≠ j) :
    (starEdge (A := A) hij).edgeSet.ncard = 1 := by
  rw [starEdge_edge, Set.ncard_singleton]

lemma starEdge_acyclic (hij : i ≠ j) :
    (starEdge (A := A) hij).coe.IsAcyclic :=
  (IsTree.coe_subgraphOfAdj hij).isAcyclic

lemma starEdge_meet (hij : i ≠ j) (hi : i ∈ H.verts) :
    (H.verts ∩ (starEdge (A := A) hij).verts).Nonempty := by
  refine ⟨i, hi, ?_⟩
  simp [starEdge, subgraphOfAdj_verts]

lemma star_cap (hij : i ≠ j) :
    capFactor (R.N^P.ζ) R.eventW (starEdge (A := A) hij) = 1 :=
  capFactor_eq_one_of_isAcyclic (Real.rpow_pos_of_pos R.nn _) R.eventW _
    (starEdge_acyclic hij) (fun e _ => (R.event_pos e).le)

lemma star_variation (hm : 0 < blockCount R.N) (hij : i ≠ j)
    (ℓ : (Set.toFinite (starEdge (A := A) hij).edgeSet).toFinset →
      Fin (blockCount R.N)) :
    stampVariation (stampedOfEdgeFun hm (starEdge (A := A) hij) ℓ) ≤ 2 := by
  have h := stampVariation_le_two_mul_edgeCount
    (stampedOfEdgeFun hm (starEdge (A := A) hij) ℓ)
  have hc : edgeCount (stampedOfEdgeFun hm (starEdge (A := A) hij) ℓ) = 1 := by
    change (stampedOfEdgeFun hm (starEdge (A := A) hij) ℓ).sub.edgeSet.ncard = 1
    -- stampedOfEdgeFun keeps the same underlying subgraph
    simpa [stampedOfEdgeFun, stampedOfFun] using starEdge_ncard (A := A) hij
  rw [hc] at h
  norm_num at h
  exact h

lemma star_supportF (hm : 0 < blockCount R.N) (hij : i ≠ j) {C : ℝ} (hC : 2 ≤ C) :
    supportF hm (starEdge (A := A) hij)
        (capFactor (R.N^P.ζ) R.eventW (starEdge (A := A) hij)) R.partW C =
      R.eventW s(i, j) := by
  rw [R.star_cap (P := P) hij]
  unfold supportF
  rw [one_mul]
  have hall : ∀ ℓ :
      (Set.toFinite (starEdge (A := A) hij).edgeSet).toFinset →
        Fin (blockCount R.N),
      stampVariation (stampedOfEdgeFun hm (starEdge (A := A) hij) ℓ) ≤ C :=
    fun ℓ => (R.star_variation hm hij ℓ).trans hC
  simp [hall]
  let E := (Set.toFinite (starEdge (A := A) hij).edgeSet).toFinset
  have hE : E = {s(i, j)} := by
    ext e
    simp [E, starEdge_edge (A := A) hij]
  let e0 : E := ⟨s(i, j), by simp [hE]⟩
  have he0 : ∀ e : E, e = e0 := fun e =>
    Subtype.ext (by
      have : e.val = s(i, j) := by
        have hm : e.val ∈ E := e.property
        simpa [hE] using hm
      simp [e0, this])
  have hprod : ∀ ℓ : E → Fin (blockCount R.N),
      (∏ e : E, R.partW e.val (ℓ e)) = R.partW s(i, j) (ℓ e0) := by
    intro ℓ
    refine (Fintype.prod_eq_single e0 ?_).trans ?_
    · intro e hne
      exact (hne (he0 e)).elim
    · rfl
  have hp : ∀ ℓ : E → Fin (blockCount R.N),
      (∏ e ∈ E.attach, R.partW (↑e) (ℓ e)) = R.partW s(i, j) (ℓ e0) := by
    intro ℓ
    have hA : E.attach = {e0} := by
      ext e
      simp [he0 e, e0]
    rw [hA, Finset.prod_singleton]
  rw [Finset.sum_congr rfl (fun ℓ _ => hp ℓ)]
  let ev : (E → Fin (blockCount R.N)) ≃ Fin (blockCount R.N) :=
    { toFun := fun ℓ => ℓ e0
      invFun := fun l _ => l
      left_inv := fun ℓ => funext fun e => by rw [he0 e]
      right_inv := fun _ => rfl }
  have hsum :
      (∑ ℓ : E → Fin (blockCount R.N), R.partW s(i, j) (ℓ e0)) =
        ∑ l, R.partW s(i, j) l :=
    Fintype.sum_equiv ev _ _ (fun _ => rfl)
  convert hsum.trans (R.part_sum s(i, j))

lemma starEdge_rank (hij : i ≠ j)
    (hf : s(i, j) ∉ R.marked P.ν) :
    CoulombR3.Section3.exteriorRank (R.marked P.ν) (starEdge (A := A) hij) = 0 := by
  unfold CoulombR3.Section3.exteriorRank
  have he : (starEdge (A := A) hij).edgeSet.ncard = 1 := starEdge_ncard hij
  have hv : (starEdge (A := A) hij).verts.ncard = 2 := by
    simp [starEdge, subgraphOfAdj_verts, hij]
  have hinter : ((starEdge (A := A) hij).edgeSet ∩ (R.marked P.ν : Set _)).ncard = 0 := by
    rw [starEdge_edge]
    simp [hf]
  rw [he, hv, hinter]

/-- Sum of exterior star weights at a deep vertex, from `Append.appended`. -/
theorem deep_star_weight
    (hsc : Scale P.K P.r (⌈c * Real.log R.N⌉₊) P.δ R.N c B C α ε)
    (hr : R.rankControl P c B)
    (hpairs : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (hε : ε ≤ 1) (hC : 2 ≤ C)
    (hl : 1 ≤ ⌈c * Real.log R.N⌉₊)
    (hi : i ∈ H.verts) (hdeep : R.DeepSet H)
    (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hζs : P.ζ < 1/3 - 5 * R.L.nu) :
    (∑ j : Fin A.n, if j ∈ H.verts then 0 else R.eventW s(i, j)) ≤
      bound 1 R.N c (ε + drop False α ε) := by
  let S : Finset ((Complete A.n).Subgraph) :=
    (Finset.univ.filter fun j : Fin A.n => j ∉ H.verts).image fun j =>
      if h : i ≠ j then starEdge (A := A) h else ⊥
  have hgood : ∀ D ∈ S, D.Connected ∧ D.edgeSet.Nonempty ∧
      D.edgeSet.ncard ≤ 1 + P.r ∧
      CoulombR3.Section3.exteriorRank (R.marked P.ν) D + 2 ≤ P.r ∧
      Disjoint H.edgeSet D.edgeSet ∧ (H.verts ∩ D.verts).Nonempty ∧
      (False → 1 < CoulombR3.Section3.exteriorRank (R.marked P.ν) D +
        (H.verts ∩ D.verts).ncard) := by
    intro D hD
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hD
    have hj' : j ∉ H.verts := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun eq => hj' (eq ▸ hi)
    rw [dif_pos hij]
    have hnot : s(i, j) ∉ H.edgeSet := by
      intro he
      have hadj : H.Adj i j := he
      exact hj' hadj.snd_mem
    have hfree : s(i, j) ∉ R.marked P.ν := by
      obtain ⟨k, hk⟩ := hdeep.covers i hi
      have hne : s(i, j) ≠ s(i, k) := by
        intro eq
        have : j = k := by
          rcases Sym2.eq_iff.mp eq with h|h
          · exact h.2
          · exact (hij h.2.symm).elim
        exact hj' (this ▸ hk.snd_mem)
      have hw := hpairs.low hk (Or.inl rfl) hij hne
      intro hm
      have hnd : ¬ s(i, j).IsDiag := by
        simpa using hij
      have hfuse : R.G.fuse R.L (R.label s(i, j)) := by
        change R.G.Q (R.label s(i, j)) ≤ R.N^(-(1/3:ℝ)+R.L.nu)
        have := (Finset.mem_filter.mp hm).2.2
        rwa [hν] at this
      have hbig := R.G.fuse_weight R.L (R.sizes s) hfuse
      have hlow : R.eventW s(i, j) ≤ R.N^P.ζ := hw
      have hlt : R.N^P.ζ < R.N^(1/3 - 5*R.L.nu) :=
        Real.rpow_lt_rpow_of_exponent_lt R.G.N_one hζs
      have : R.eventW s(i, j) = R.G.w (R.label s(i, j)) := rfl
      exact (hlt.trans_le (this ▸ hbig)).not_ge hlow
    refine ⟨starEdge_connected hij, ?_, ?_, ?_, ?_, starEdge_meet hij hi, False.elim⟩
    · exact ⟨s(i, j), by simp [starEdge_edge hij]⟩
    · rw [starEdge_ncard hij]; omega
    · have hrk := starEdge_rank (R := R) (P := P) hij hfree
      have := P.range.2.1
      omega
    · rw [starEdge_edge hij]
      exact Set.disjoint_singleton_right.2 hnot
  have happ := appended hsc (R.rank_budget hr) (one_le_blockCount R.P.sample)
    hpairs (R.prices hε R.one) hl S hgood
  -- identify the sum of supportF with the star weight sum
  have hinj : Set.InjOn (fun j : Fin A.n =>
      if h : i ≠ j then starEdge (A := A) h else ⊥)
      ↑(Finset.univ.filter fun j : Fin A.n => j ∉ H.verts) := by
    intro a ha b hb eq
    have ha' : a ∉ H.verts := (Finset.mem_filter.mp ha).2
    have hb' : b ∉ H.verts := (Finset.mem_filter.mp hb).2
    have hia : i ≠ a := fun e => ha' (e ▸ hi)
    have hib : i ≠ b := fun e => hb' (e ▸ hi)
    simp [hia, hib] at eq
    have : s(i, a) = s(i, b) := by
      have := congrArg Subgraph.edgeSet eq
      simpa [starEdge_edge] using this
    rcases Sym2.eq_iff.mp this with h|h
    · exact h.2
    · exact (hia h.2.symm).elim
  have hsum :
      (∑ D ∈ S, supportF (one_le_blockCount R.P.sample) D
          (capFactor (R.N^P.ζ) R.eventW D) R.partW C) =
        ∑ j : Fin A.n, if j ∈ H.verts then 0 else R.eventW s(i, j) := by
    unfold S
    rw [Finset.sum_image hinj]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj' : j ∈ H.verts
    · simp [hj']
    · have hij : i ≠ j := fun eq => hj' (eq ▸ hi)
      rw [if_pos hj', dif_pos hij, if_neg hj']
      exact R.star_supportF (P := P) (one_le_blockCount R.P.sample) hij hC
  rw [← hsum]
  exact happ

lemma deep_star_small
    (s : R.Stopped) (tr : R.traceSize) (hc : R.q.c ≤ 1/10)
    (hdeep : R.DeepSet H) (hi : i ∈ H.verts)
    (hεc : 4 * R.q.c ≤ ε)
    (htree : R.smallTrees 2 δtree) (hδ : δtree ≤ 3 * ε / 2)
    (hboost : boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c))
    (hbin : 2*ε < 1/3 - 5*R.L.nu)
    {j : Fin A.n} (hj : j ∉ H.verts) :
    ¬ R.P.tiny (R.label s(i,j)) ∧ R.eventW s(i,j) ≤ R.N^(2*ε) := by
  have hwε := R.deep_cross_weight s tr hc hεc htree hδ hboost hdeep hi hj
  refine ⟨?_, hwε⟩
  intro ht
  have hbinw := R.binary_start ht
  have : R.N^(1/3 - 5*R.L.nu) ≤ R.N^(2*ε) := hbinw.trans hwε
  exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one hbin).not_ge this

/-- Absorption of the internal star budget into `N^{4ε}`. -/
lemma deep_absorb
    (hε : 0 < ε) (hC : 0 ≤ R.secantC S) (hCd : 2 ≤ Cdagger)
    (hN1 : 1 < R.N)
    (hcost : R.secantC S * (1+Cdagger) * R.Z *
      Real.exp (203 / c) ≤ R.N^(3*ε/2)) :
    R.secantC S * (1+Cdagger) * R.Z *
        Real.sqrt (bound 1 R.N c ((ε/2) + drop False α (ε/2)) *
          bound 1 R.N c ((ε/2) + drop False α (ε/2))) ≤
      R.N^(4*ε) := by
  have hdrop : drop False α (ε/2) = 4*(ε/2) := by simp [drop]
  have hb : bound 1 R.N c ((ε/2) + drop False α (ε/2)) =
      Real.exp (203 / c) * R.N^(5*(ε/2)) := by
    unfold bound
    rw [hdrop]
    congr 2
    ring_nf
    ring
  have hsqrt : Real.sqrt (bound 1 R.N c ((ε/2) + drop False α (ε/2)) *
      bound 1 R.N c ((ε/2) + drop False α (ε/2))) =
      bound 1 R.N c ((ε/2) + drop False α (ε/2)) := by
    rw [← sq, Real.sqrt_sq]
    unfold bound; positivity
  rw [hsqrt, hb]
  have hmul := mul_le_mul_of_nonneg_right hcost
    (Real.rpow_nonneg R.nn.le (5*(ε/2)))
  have hassoc :
      R.secantC S * (1+Cdagger) * R.Z * (Real.exp (203 / c) * R.N^(5*(ε/2))) =
        R.secantC S * (1+Cdagger) * R.Z * Real.exp (203 / c) * R.N^(5*(ε/2)) := by
    ring
  rw [hassoc]
  refine hmul.trans ?_
  have : R.N^(3*ε/2) * R.N^(5*(ε/2)) = R.N^(4*ε) := by
    rw [← Real.rpow_add R.nn]
    congr 1
    ring
  rwa [this]

/-- Deep kernel integral `∑_{j ∈ V^c} ∫ k_{ij} ≤ N^{4ε}` after Cauchy--Schwarz.
The star sum is taken at the internal budget `ε/2`, and the regular secant
supplies a fixed multiple of `A₀ log N`. -/
theorem deep_kernel_closed (S : Trial A)
    (hscR : Scale P.K P.r (⌈c * Real.log R.N⌉₊) P.δ R.N c B C α (ε/2))
    (hscS : Scale P.K P.r (⌈c * Real.log S.N⌉₊) P.δ S.N c B C α (ε/2))
    (hrR : R.rankControl P c B) (hrS : S.rankControl P c B)
    (hpR : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε/2)) R.eventW)
    (hpS : Pairs H (S.marked P.ν) (S.N^P.ζ) (S.N^(1-ε/2)) S.eventW)
    (hε : ε ≤ 1) (hC : 2 ≤ C) (hl : 1 ≤ ⌈c * Real.log R.N⌉₊)
    (hi : i ∈ H.verts) (hdR : R.DeepSet H) (hdS : S.DeepSet H)
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hζR : P.ζ < 1/3 - 5 * R.L.nu) (hζS : P.ζ < 1/3 - 5 * S.L.nu)
    (hN : R.N = S.N)
    (hCd : 2 ≤ Cdagger)
    (hdRsc : 2 * R.q.df ≤ R.q.D) (hdSsc : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexpS : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hcR : R.q.c ≤ 1/10) (hcS : S.q.c ≤ 1/10)
    (hεcR : 4 * R.q.c ≤ ε) (hεcS : 4 * S.q.c ≤ ε)
    (htreeR : R.smallTrees 2 δtree) (htreeS : S.smallTrees 2 δtree)
    (hδ : δtree ≤ 3 * ε / 2)
    (hboostR : boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c))
    (hboostS : boostC A * Real.log S.N ≤ S.N^(ε / 2 - 2 * S.q.c))
    (hbinR : 2*ε < 1/3 - 5*R.L.nu) (hbinS : 2*ε < 1/3 - 5*S.L.nu)
    (hεpos : 0 < ε)
    (hcost : R.secantC S * (1+Cdagger) * R.Z *
      Real.exp (203 / c) ≤ R.N^(3*ε/2)) :
    (∑ j : Fin A.n, if j ∈ H.verts then 0 else
        ∫ t in R.commonSet S, R.kernel S (R.label s(i,j)) (S.label s(i,j)) t) ≤
      R.N^(4*ε) := by
  have hε2 : ε/2 ≤ 1 := by linarith
  have hR := R.deep_star_weight (ε := ε/2) hscR hrR hpR hε2 hC hl hi hdR sR hνR hζR
  have hS := S.deep_star_weight (ε := ε/2) hscS hrS hpS hε2 hC
    (by simpa [hN] using hl) hi hdS sS hνS hζS
  have hRnn : 0 ≤ ∑ j : Fin A.n, if j ∈ H.verts then 0 else R.eventW s(i, j) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> simp [R.event_pos]
  have hSnn : 0 ≤ ∑ j : Fin A.n, if j ∈ H.verts then 0 else S.eventW s(i, j) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> simp [S.event_pos]
  have hcs := sum_sqrt_mul_le_sqrt_mul_sum (Finset.univ)
    (fun j => if j ∈ H.verts then 0 else R.eventW s(i, j))
    (fun j => if j ∈ H.verts then 0 else S.eventW s(i, j))
    (fun j _ => by split_ifs <;> simp [R.event_pos])
    (fun j _ => by split_ifs <;> simp [S.event_pos])
  have hsqrt :
      (∑ j : Fin A.n, if j ∈ H.verts then 0 else
          Real.sqrt (R.eventW s(i, j) * S.eventW s(i, j))) ≤
        Real.sqrt (bound 1 R.N c ((ε/2) + drop False α (ε/2)) *
          bound 1 R.N c ((ε/2) + drop False α (ε/2))) := by
    have h1 :
        (∑ j : Fin A.n, Real.sqrt ((if j ∈ H.verts then 0 else R.eventW s(i, j)) *
            (if j ∈ H.verts then 0 else S.eventW s(i, j)))) ≤
          Real.sqrt ((∑ j : Fin A.n, if j ∈ H.verts then 0 else R.eventW s(i, j)) *
            ∑ j : Fin A.n, if j ∈ H.verts then 0 else S.eventW s(i, j)) := hcs
    have h2 :
        (∑ j : Fin A.n, if j ∈ H.verts then 0 else
            Real.sqrt (R.eventW s(i, j) * S.eventW s(i, j))) =
          ∑ j : Fin A.n, Real.sqrt ((if j ∈ H.verts then 0 else R.eventW s(i, j)) *
            (if j ∈ H.verts then 0 else S.eventW s(i, j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [h2]
    refine h1.trans (Real.sqrt_le_sqrt ?_)
    have hb : 0 ≤ bound 1 R.N c ((ε/2) + drop False α (ε/2)) := by
      unfold bound; positivity
    have hS' : (∑ j : Fin A.n, if j ∈ H.verts then 0 else S.eventW s(i, j)) ≤
        bound 1 R.N c ((ε/2) + drop False α (ε/2)) := by
      simpa [hN] using hS
    exact mul_le_mul hR hS' hSnn hb
  have hsmall : ∀ j, j ∉ H.verts →
      ¬ R.P.tiny (R.label s(i,j)) ∧ ¬ S.P.tiny (S.label s(i,j)) ∧
        R.eventW s(i,j) ≤ R.N^(2*ε) ∧ S.eventW s(i,j) ≤ S.N^(2*ε) := by
    intro j hj
    have hR' := R.deep_star_small (ε := ε) sR tR hcR hdR hi hεcR htreeR hδ hboostR hbinR hj
    have hS' := S.deep_star_small (ε := ε) sS tS hcS hdS hi hεcS htreeS hδ hboostS hbinS hj
    exact ⟨hR'.1, hS'.1, hR'.2, by simpa [hN] using hS'.2⟩
  have hsec : 0 ≤ R.secantC S := R.secantC_nn S
  have hden : 0 < R.secantC S * (1+Cdagger) * R.Z := by
    have hpos : 0 < R.secantC S := by
      have hIC : 0 < R.IC := Real.sqrt_pos.mpr (mul_pos (by norm_num) R.dist_pos)
      have hRC := S.RC_pos
      have hSIC := S.IC_nn
      have hRCnn := R.RC_pos.le
      unfold secantC
      nlinarith
    exact mul_pos (mul_pos hpos (by linarith)) R.Z_pos
  have habs := R.deep_absorb S (α := α) hεpos hsec hCd hscR.growth hcost
  refine (R.deep_kernel_bound S sR sS tR tS hz hCd hdRsc hdSsc hexp hexpS hN
    i hi hsmall ?_ hden).trans_eq rfl
  refine hsqrt.trans ?_
  exact (le_div_iff₀ hden).2 (by rwa [mul_comm] at habs)

/-- Proposition 5.5, `p:diag`: selected paths and joints, deep singleton transfers, and the deep kernel integral. -/
theorem proposition_diag
    (wrd : R.WordData S k Cdagger d₀)
    (hk : 0 ≤ k)
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hA0 : A₀ = R.P.a.A₀)
    (hcmp : k * (R.secantC S * (1+Cdagger)) ≤ 2 * Lmass)
    (hcl : R.CrossLight S H ε)
    (hang : 2*ε < 1/3 - 3*R.L.chi)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexpS : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hL : 0 < Lmass) (hA : 0 < A₀)
    (prep : ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
      (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      Selected P.K P.g P.r P.δ α ε P.ζ c B R.N F H w wl →
      let r : Rules U := ⟨H, F, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩
      RangeData r P.r ∧ ∀ (J : Family U) {x y : U}
        {Q : (⊤ : SimpleGraph U).Walk x y},
        Along r J Q → BagBound r J P.r R.N c ε α w)
    (fact : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T k Lmass R.N ε)
    (factJ : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T (2 * k) Lmass R.N ε)
    (hC : 0 ≤ k)
    (hu : 0 ≤ U) (hn : 2 ≤ R.N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνR : ν ≤ R.L.nu) (hνS : ν ≤ S.L.nu)
    (hU : jointFee (A := A) k *
      (k * 4 * (R.N^(3*ν) * R.K^3 + S.N^(3*ν) * S.K^3)) ≤
      U * R.N^(3*ν))
    (count : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k U T) ≤ R.N^ε)
    (countJ : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) U T) ≤ R.N^ε)
    (ht : R.commonTime S ≤ T)
    (hN : R.N = S.N) (hνP : P.ν = R.L.nu) (hνPS : P.ν = S.L.nu)
    (hαR : α * (P.r : ℝ) < 1)
    (readyR : R.DiagReady P c B α ξ (diagCost A))
    (readyS : S.DiagReady P c B α ξ (diagCost A))
    (hAllow : Allowance R.N c ξ)
    (hpow : A.b ^ diagPower A ≤ R.N ^ (ξ / 8))
    (hξε : ξ ≤ ε)
    (hbinR : 2*ε < 1/3 - 5*R.L.nu) (hbinS : 2*ε < 1/3 - 5*S.L.nu) :
    (Selected P.K P.g P.r P.δ α ε P.ζ c B R.N (R.marked P.ν) H R.eventW R.partW →
      Selected P.K P.g P.r P.δ α ε P.ζ c B S.N (S.marked P.ν) H S.eventW S.partW →
      Propagation H (R.commonTime S) T R.N ε ν (R.diagKernel S k)
        (R.markedPassage S ν) ∧
      (∀ i j : Fin A.n, H.Adj i j → R.markedJoint S ν s(i,j) →
        R.SameCell S (R.label s(i,j)) →
        ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
          let e := R.label s(i,j)
          ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).transfer t s‖ ≤
            R.N^(6*ε+3*ν) ∧
          ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).response t s‖ ≤
            R.N^(6*ε+3*ν) * |t-s|)) ∧
    (R.DeepSet H → S.DeepSet H →
      R.q.c ≤ 1/10 → S.q.c ≤ 1/10 →
      4 * R.q.c ≤ ε → 4 * S.q.c ≤ ε →
      R.smallTrees 2 δtree → S.smallTrees 2 δtree →
      δtree ≤ 3 * ε / 2 →
      boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c) →
      boostC A * Real.log S.N ≤ S.N^(ε / 2 - 2 * S.q.c) →
      Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW →
      Pairs H (S.marked P.ν) (S.N^P.ζ) (S.N^(1-ε)) S.eventW →
      R.rankControl P c B → S.rankControl P c B →
      P.ν = R.L.nu → P.ν = S.L.nu →
      P.ζ < 1/3 - 5 * R.L.nu → P.ζ < 1/3 - 5 * S.L.nu →
      0 < c → 0 < B → 0 < blockCount R.N →
      200 * B * (48 * (1 + (P.r : ℝ))) + (48 * (1 + (P.r : ℝ)))^2 ≤ ε * B^2 →
      (∀ n ≤ ⌈c * Real.log R.N⌉₊, (n : ℝ) ≤ 2 * c * Real.log R.N) →
      (1 : ℝ) ≤ 100 * c * Real.log R.N →
      (2 : ℝ) ≤ 100 * B →
      (∀ n ≤ ⌈c * Real.log R.N⌉₊, 1 + n ≤ ⌊300 * c * Real.log R.N⌋₊) →
      (∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount R.N)},
        (∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l) →
        Real.exp (penaltyS c B (Real.log R.N) (R.pairStamp hadj l)) *
          (blockCount R.N : ℝ) * R.N^(1 + P.δ - ε) ≤ R.eventW s(a, a')) →
      (∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount S.N)},
        (∀ l', S.partW s(a, a') l' ≤ S.partW s(a, a') l) →
        Real.exp (penaltyS c B (Real.log S.N) (S.pairStamp hadj l)) *
          (blockCount S.N : ℝ) * S.N^(1 + P.δ - ε) ≤ S.eventW s(a, a')) →
      ∀ i ∈ H.verts,
        (∀ (I : Fin A.n → Trip (R.commonTime S)),
          totalTime I (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T →
          ∀ Af : Fin A.n → Field (Fin A.n) R3,
          (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
            Raw (R.diagKernel S k) (R.commonTime S) (cross H v) (Af v)) →
          ∃ Rf : Fin A.n → Op (R3 × R3),
            (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
              Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
            ∀ Rf : Fin A.n → Op (R3 × R3),
              (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                Transfer (I v) (cross H v) (Af v) (Rf v)) →
              (ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support).det = 1 ∧
              ‖ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
                R.N^(6*ε)) ∧
        (Scale P.K P.r (⌈c * Real.log R.N⌉₊) P.δ R.N c B C α (ε/2) →
          Scale P.K P.r (⌈c * Real.log S.N⌉₊) P.δ S.N c B C α (ε/2) →
          Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε/2)) R.eventW →
          Pairs H (S.marked P.ν) (S.N^P.ζ) (S.N^(1-ε/2)) S.eventW →
          2 ≤ C → 1 ≤ ⌈c * Real.log R.N⌉₊ →
          R.q.c ≤ 1/10 → S.q.c ≤ 1/10 →
          4 * R.q.c ≤ ε → 4 * S.q.c ≤ ε →
          R.smallTrees 2 δtree → S.smallTrees 2 δtree →
      δtree ≤ 3 * ε / 2 →
          boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c) →
          boostC A * Real.log S.N ≤ S.N^(ε / 2 - 2 * S.q.c) →
          2*ε < 1/3 - 5*R.L.nu → 2*ε < 1/3 - 5*S.L.nu →
          R.secantC S * (1+Cdagger) * R.Z * Real.exp (203 / c) ≤ R.N^(3*ε/2) →
          (∑ j : Fin A.n, if j ∈ H.verts then 0 else
            ∫ t in R.commonSet S, R.kernel S (R.label s(i,j)) (S.label s(i,j)) t) ≤
            R.N^(4*ε))) := by
  refine ⟨?_, ?_⟩
  · intro selR selS
    exact R.proposition_diag_of_selected S wrd hk sR sS tR tS hz hA0 hcmp
      hcl hang hCd hdfR hdfS hexp hexpS hL hA
      prep selR selS hN hνP hνPS hbinR hbinS hαR factJ hu hn he he1 ha hnε hν hν1 hνR hνS
      hU countJ ht readyR readyS hAllow hpow hξε
  · intro hdR hdS hcR hcS hεcR hεcS htreeR htreeS hδ hboostR hboostS
      hpR hpS hrR hrS hνR' hνS' hζR hζS hc hB hm hbig hsmall hsize hvarB
      hlim hhighR hhighS i hi
    have hN1 : 1 < R.N := by linarith
    have q := R.deep_range (P := P) (H := H) (c := c) hpR hdR ⟨i, hi⟩ hc hN1
    have hclDeep := R.crossLight_of_deep S sR sS tR tS hcR hcS hdR hdS
      hεcR hεcS htreeR htreeS hδ hboostR hboostS hbinR hbinS
    refine ⟨?_, ?_⟩
    · intro I hI Af cfg
      refine R.deep_transfer S wrd hk sR sS tR tS hz hA0 hcmp hclDeep hang hCd
        hdfR hdfS hexp hexpS hN hL hA q hi ?_ ?_
        fact hC hu hn he he1 ha hnε hν hν1 count ht I hI Af cfg
      · intro J tr
        exact R.deep_nil_bagBound (P := P) (H := H) (α := α) hpR hdR sR hνR' hζR hrR hi tr
          hc hB he hN1 hm hbig hsmall hsize hvarB hlim hhighR
      · intro J tr
        have hbinR : 2 * ε < 1 / 3 - 5 * R.L.nu := hbinR
        have trS : Along (S.diagRules (P := P) (H := H) c) J
            (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i) :=
          (along_congr (R := R) (S := S) (H := H) (P := P) (c := c)
            (FR := R.marked P.ν) (FS := S.marked P.ν) hN).1
            (by simpa [diagRules, rulesOf] using tr)
        have hNS : 1 < S.N := by simpa [hN] using hN1
        have hmS : 0 < blockCount S.N := by simpa [hN] using hm
        have hsmallS : ∀ n ≤ ⌈c * Real.log S.N⌉₊, (n : ℝ) ≤ 2 * c * Real.log S.N := by
          simpa [hN] using hsmall
        have hsizeS : (1 : ℝ) ≤ 100 * c * Real.log S.N := by simpa [hN] using hsize
        have hlimS : ∀ n ≤ ⌈c * Real.log S.N⌉₊, 1 + n ≤ ⌊300 * c * Real.log S.N⌋₊ := by
          simpa [hN] using hlim
        have bag := S.deep_nil_bagBound (P := P) (H := H) (α := α) hpS hdS sS hνS' hζS hrS hi trS
          hc hB he hNS hmS hbig hsmallS hsizeS hvarB hlimS hhighS
        have hun := outer_unmarked_of_along (R := R) (S := S) (H := H) (P := P) (c := c)
          sR sS hνR' hνS' hbinR hbinS hclDeep
          (by simpa [diagRules, rulesOf] using tr)
        have bagR := bagBound_congr_deep (R := R) (S := S) (H := H) (P := P)
          (c := c) (α := α) (ε := ε) hN
          (by simpa [diagRules, rulesOf] using tr) hpR hpS hdR hdS ⟨i, hi⟩
          hun.1 hun.2 (by simpa [diagRules, rulesOf] using bag)
        simpa [diagRules, rulesOf] using bagR
    · intro hscR hscS hpR2 hpS2 hC2 hl hcR' hcS' hεcR' hεcS' htreeR' htreeS' hδ'
        hboostR' hboostS' hbinR hbinS hcost
      exact R.deep_kernel_closed S hscR hscS hrR hrS hpR2 hpS2 he1 hC2 hl hi hdR hdS
        sR sS tR tS hz hνR' hνS' hζR hζS hN hCd hdfR hdfS hexp hexpS
        hcR' hcS' hεcR' hεcS' htreeR' htreeS' hδ' hboostR' hboostS'
        hbinR hbinS he hcost

end
end NewtonI.Physical.Trial



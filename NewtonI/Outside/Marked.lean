import NewtonI.Outside.Labels
import NewtonI.Outside.Deep
import NewtonI.Diagonal.Cross
import NewtonI.Physical.Uniform
import NewtonI.Selection.Boundary

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Append
set_option maxRecDepth 3600
variable {A : Cover.Family} (R : Trial A) (S : Trial A)
variable {P : Ranks} {H : (Complete A.n).Subgraph} {c B α ε δtree : ℝ}

lemma label_eq (l : PairId A.n) : R.label l = S.label l := rfl

lemma norm_diff_swap (x : State A.n) (i j : Fin A.n) :
    ‖diff x i j‖ = ‖diff x j i‖ := by
  show ‖(x i).1 - (x j).1‖ = ‖(x j).1 - (x i).1‖
  exact norm_sub_rev _ _

lemma speedScale_swap (x : State A.n) (i j : Fin A.n) :
    speedScale x i j = speedScale x j i := by
  dsimp [speedScale, relV, Pair.q]
  rw [norm_diff_swap x i j, norm_sub_rev (x i).2]

lemma speedScale_congr {i j : Fin A.n}
    (hi : R.P.x i = S.P.x i) (hj : R.P.x j = S.P.x j) :
    speedScale R.P.x i j = speedScale S.P.x i j := by
  dsimp [speedScale, relV]
  have hd : diff R.P.x i j = diff S.P.x i j := by
    show (R.P.x i).1 - (R.P.x j).1 = (S.P.x i).1 - (S.P.x j).1
    rw [hi, hj]
  rw [hd, hi, hj]

lemma Q_eq_init {i j : Fin A.n} (hne : i ≠ j)
    (hi : R.P.x i = S.P.x i) (hj : R.P.x j = S.P.x j) :
    R.G.Q (R.label s(i, j)) = S.G.Q (S.label s(i, j)) := by
  have hR : R.G.Q (R.label s(i, j)) = speedScale R.P.x i j := by
    rw [label, edge_pair R.thre hne]
    change (R.P.pulse (Edge.make hne).ne).Q = _
    rw [R.P.pulseQ (Edge.make hne).ne]
    rcases Edge.orientation hne with h | h
    · simp [h.1, h.2]
    · simpa [h.1, h.2] using speedScale_swap R.P.x j i
  have hS : S.G.Q (S.label s(i, j)) = speedScale S.P.x i j := by
    rw [label, edge_pair S.thre hne]
    change (S.P.pulse (Edge.make hne).ne).Q = _
    rw [S.P.pulseQ (Edge.make hne).ne]
    rcases Edge.orientation hne with h | h
    · simp [h.1, h.2]
    · simpa [h.1, h.2] using speedScale_swap S.P.x j i
  rw [hR, hS, R.speedScale_congr S hi hj]

lemma marked_iff_Q {l : PairId A.n} (hν : P.ν = R.L.nu) :
    l ∈ R.marked P.ν ↔ ¬ l.IsDiag ∧ R.G.Q (R.label l) ≤ R.N ^ (-(1 / 3 : ℝ) + R.L.nu) := by
  simp [marked, hν]

/-- Exterior edges see the same initial phases, hence the same marked test. -/
lemma marked_exterior
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hN : R.N = S.N) (hL : R.L.nu = S.L.nu)
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i)
    {i j : Fin A.n} (hi : i ∉ H.verts) (hj : j ∉ H.verts) :
    s(i, j) ∈ R.marked P.ν ↔ s(i, j) ∈ S.marked P.ν := by
  by_cases hne : i = j
  · subst hne
    simp [marked, Sym2.mk_isDiag_iff]
  · have hQ := R.Q_eq_init S hne (hx i hi) (hx j hj)
    have hdiag : ¬ (s(i, j) : PairId A.n).IsDiag := by
      simpa [Sym2.mk_isDiag_iff] using hne
    constructor
    · intro hm
      have hR := (R.marked_iff_Q hνR).1 hm
      refine (S.marked_iff_Q hνS).2 ⟨hdiag, ?_⟩
      have := hR.2
      rw [hQ, hN, hL] at this
      exact this
    · intro hm
      have hS := (S.marked_iff_Q hνS).1 hm
      refine (R.marked_iff_Q hνR).2 ⟨hdiag, ?_⟩
      have := hS.2
      rw [← hQ, ← hN, ← hL] at this
      exact this

lemma not_marked_of_weight (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hζ : P.ζ < 1 / 3 - 5 * R.L.nu) {l : PairId A.n}
    (hw : R.eventW l ≤ R.N ^ P.ζ) :
    l ∉ R.marked P.ν := by
  intro hm
  have hnd : ¬ l.IsDiag := (Finset.mem_filter.mp hm).2.1
  have hfuse : R.G.fuse R.L (R.label l) := by
    change R.G.Q (R.label l) ≤ R.N ^ (-(1 / 3 : ℝ) + R.L.nu)
    have := (Finset.mem_filter.mp hm).2.2
    rwa [hν] at this
  have hbig := R.G.fuse_weight R.L (R.sizes s) hfuse
  have hlt : R.N ^ P.ζ < R.N ^ (1 / 3 - 5 * R.L.nu) :=
    Real.rpow_lt_rpow_of_exponent_lt R.G.N_one hζ
  have : R.eventW l = R.G.w (R.label l) := rfl
  exact (hlt.trans_le (this ▸ hbig)).not_ge hw

lemma not_marked_of_cross_weight (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hε : 2 * ε < 1 / 3 - 5 * R.L.nu) {l : PairId A.n}
    (hw : R.eventW l ≤ R.N ^ (2 * ε)) :
    l ∉ R.marked P.ν := by
  intro hm
  have hfuse : R.G.fuse R.L (R.label l) := by
    change R.G.Q (R.label l) ≤ R.N ^ (-(1 / 3 : ℝ) + R.L.nu)
    have := (Finset.mem_filter.mp hm).2.2
    rwa [hν] at this
  have hbig := R.G.fuse_weight R.L (R.sizes s) hfuse
  have hlt : R.N ^ (2 * ε) < R.N ^ (1 / 3 - 5 * R.L.nu) :=
    Real.rpow_lt_rpow_of_exponent_lt R.G.N_one hε
  have : R.eventW l = R.G.w (R.label l) := rfl
  exact (hlt.trans_le (this ▸ hbig)).not_ge hw

lemma not_marked_cross_boundary
    (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hε : 2 * ε < 1 / 3 - 5 * R.L.nu)
    (Hch : Chart A) (hsub : Hch.1.sub = H)
    (hB : R.Boundary P c B α ε Hch)
    {i j : Fin A.n} (hi : i ∈ H.verts) (hj : j ∉ H.verts) :
    s(i, j) ∉ R.marked P.ν :=
  R.not_marked_of_cross_weight s hν hε
    (R.cross_weight_of_boundary (P := P) (c := c) (B := B) (α := α)
      Hch hsub hB hi hj)

lemma not_marked_deep_incident
    (s : R.Stopped) (tr : R.traceSize) (hc : R.q.c ≤ 1 / 10)
    (hν : P.ν = R.L.nu) (hζ : P.ζ < 1 / 3 - 5 * R.L.nu)
    (htree : R.smallTrees 2 R.L.deltaStar)
    (hζb : boostC A * Real.log R.N ≤ R.N ^ (P.ζ - R.L.deltaStar - 2 * R.q.c))
    (h : R.DeepSet H)
    {i j : Fin A.n} (hi : i ∈ H.verts) (hne : i ≠ j)
    (hnot : s(i, j) ∉ H.edgeSet) :
    s(i, j) ∉ R.marked P.ν := by
  obtain ⟨k, hk⟩ := h.covers i hi
  have hne' : s(i, j) ≠ s(i, k) := by
    intro eq
    have : j = k := by
      rcases Sym2.eq_iff.mp eq with h'|h'
      · exact h'.2
      · exact (hne h'.2.symm).elim
    exact hnot (by
      have hadj : H.Adj i k := hk
      simpa [this] using (Subgraph.mem_edgeSet.mpr hadj))
  exact R.not_marked_of_weight s hν hζ
    (R.deep_low (P := P) s tr hc htree hζb h hk (Or.inl rfl) hne hne')

lemma not_marked_cross_deep
    (s : R.Stopped) (tr : R.traceSize) (hc : R.q.c ≤ 1 / 10)
    (hν : P.ν = R.L.nu) (hε : 2 * ε < 1 / 3 - 5 * R.L.nu)
    (hε4 : 4 * R.q.c ≤ ε)
    (htree : R.smallTrees 2 δtree) (hδ : δtree ≤ 3 * ε / 2)
    (hboost : boostC A * Real.log R.N ≤ R.N ^ (ε / 2 - 2 * R.q.c))
    (h : R.DeepSet H)
    {i j : Fin A.n} (hi : i ∈ H.verts) (hj : j ∉ H.verts) :
    s(i, j) ∉ R.marked P.ν :=
  R.not_marked_of_cross_weight s hν hε
    (R.deep_cross_weight s tr hc hε4 htree hδ hboost h hi hj)

/-- Missing internal edges under the selected boundary bound.
The inside estimate only controls `min(w, N^ζ)`, so markedness is excluded
when the cap already lies below the fuse weight and the inside exponent
dominates `ζ`. -/
lemma not_marked_internal_boundary
    (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hζ : P.ζ < 1 / 3 - 5 * R.L.nu)
    (hζε : 2 * ε - α < P.ζ)
    (Hch : Chart A) (hsub : Hch.1.sub = H)
    (hB : R.Boundary P c B α ε Hch)
    {i j : Fin A.n} (hi : i ∈ H.verts) (hj : j ∈ H.verts) (hne : i ≠ j)
    (hnot : s(i, j) ∉ H.edgeSet) :
    s(i, j) ∉ R.marked P.ν := by
  intro hm
  have ht : touching29 Hch.1.sub s(i, j) := by
    refine ⟨?_, i, j, rfl, by simpa [hsub] using hi, ?_⟩
    · intro he
      exact hnot (by simpa [hsub] using he)
    · exact (SimpleGraph.top_adj _ _).2 hne
  have hin : ∀ x ∈ s(i, j), x ∈ Hch.1.sub.verts := by
    intro x hx
    have : x = i ∨ x = j := by simpa [Sym2.mem_iff] using hx
    rcases this with rfl | rfl
    · simpa [hsub] using hi
    · simpa [hsub] using hj
  have hmin := (hB.2 s(i, j) ht).1 hin
  have hfuse : R.G.fuse R.L (R.label s(i, j)) := by
    change R.G.Q (R.label s(i, j)) ≤ R.N ^ (-(1 / 3 : ℝ) + R.L.nu)
    have := (Finset.mem_filter.mp hm).2.2
    rwa [hν] at this
  have hbig := R.G.fuse_weight R.L (R.sizes s) hfuse
  have hw : R.N ^ P.ζ < R.eventW s(i, j) := by
    have hlt : R.N ^ P.ζ < R.N ^ (1 / 3 - 5 * R.L.nu) :=
      Real.rpow_lt_rpow_of_exponent_lt R.G.N_one hζ
    have : R.eventW s(i, j) = R.G.w (R.label s(i, j)) := rfl
    exact hlt.trans_le (this ▸ hbig)
  have hcap : min (R.eventW s(i, j)) (R.N ^ P.ζ) = R.N ^ P.ζ :=
    min_eq_right hw.le
  have hle : R.N ^ P.ζ ≤ R.N ^ (2 * ε - α) := by
    simpa [hcap] using hmin
  exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one hζε).not_ge hle

lemma ends_of_not_diag {l : PairId A.n} (hl : ¬ l.IsDiag) :
    ∃ i j, i ≠ j ∧ l = s(i, j) := by
  induction l using Sym2.inductionOn with
  | _ i j =>
    refine ⟨i, j, ?_, rfl⟩
    simpa [Sym2.mk_isDiag_iff] using hl

lemma marked_by_labels (hνR : P.ν = R.L.nu)
    (hx : R.ExteriorLabels S H.verts)
    {i j : Fin A.n} (hi : i ∉ H.verts) (hj : j ∉ H.verts) (hne : i ≠ j) :
    s(i,j) ∈ R.marked P.ν ↔ s(i,j) ∈ S.marked P.ν := by
  have m := hx.on_pair hi hj hne
  have a := (hx.at_edge m.1 m.2).1
  simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and, hνR]
  exact and_congr Iff.rfl a

/-- Selected histories agree on marked edges outside `H`. -/
theorem marked_sdiff_selected_labels
    (sR : R.Stopped) (sS : S.Stopped)
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hN : R.N = S.N) (hL : R.L.nu = S.L.nu)
    (hx : R.ExteriorLabels S H.verts)
    (hεR : 2 * ε < 1 / 3 - 5 * R.L.nu) (hεS : 2 * ε < 1 / 3 - 5 * S.L.nu)
    (hζR : P.ζ < 1 / 3 - 5 * R.L.nu) (hζS : P.ζ < 1 / 3 - 5 * S.L.nu)
    (hζε : 2 * ε - α < P.ζ)
    (HR HS : Chart A) (hHR : HR.1.sub = H) (hHS : HS.1.sub = H)
    (hBR : R.Boundary P c B α ε HR) (hBS : S.Boundary P c B α ε HS) :
    R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset := by
  ext l
  simp only [Finset.mem_sdiff, Set.mem_toFinset]
  constructor
  · intro ⟨hm, hnot⟩
    have hnd : ¬ l.IsDiag := (Finset.mem_filter.mp hm).2.1
    obtain ⟨i, j, hne, rfl⟩ := ends_of_not_diag hnd
    refine ⟨?_, hnot⟩
    by_cases hi : i ∈ H.verts <;> by_cases hj : j ∈ H.verts
    · exact (R.not_marked_internal_boundary sR hνR hζR hζε HR hHR hBR hi hj hne hnot hm).elim
    · exact (R.not_marked_cross_boundary sR hνR hεR HR hHR hBR hi hj hm).elim
    · have : s(i, j) = s(j, i) := Sym2.eq_swap
      rw [this] at hm hnot ⊢
      exact (R.not_marked_cross_boundary sR hνR hεR HR hHR hBR hj hi hm).elim
    · exact (R.marked_by_labels S hνR hx hi hj hne).1 hm
  · intro ⟨hm, hnot⟩
    have hnd : ¬ l.IsDiag := (Finset.mem_filter.mp hm).2.1
    obtain ⟨i, j, hne, rfl⟩ := ends_of_not_diag hnd
    refine ⟨?_, hnot⟩
    by_cases hi : i ∈ H.verts <;> by_cases hj : j ∈ H.verts
    · exact (S.not_marked_internal_boundary sS hνS hζS hζε HS hHS hBS hi hj hne hnot hm).elim
    · exact (S.not_marked_cross_boundary sS hνS hεS HS hHS hBS hi hj hm).elim
    · have : s(i, j) = s(j, i) := Sym2.eq_swap
      rw [this] at hm hnot ⊢
      exact (S.not_marked_cross_boundary sS hνS hεS HS hHS hBS hj hi hm).elim
    · exact (R.marked_by_labels S hνR hx hi hj hne).2 hm

/-- Deep histories agree on marked edges outside `H`. -/
theorem marked_sdiff_deep_labels
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hcR : R.q.c ≤ 1 / 10) (hcS : S.q.c ≤ 1 / 10)
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hN : R.N = S.N) (hL : R.L.nu = S.L.nu)
    (hx : R.ExteriorLabels S H.verts)
    (hζR : P.ζ < 1 / 3 - 5 * R.L.nu) (hζS : P.ζ < 1 / 3 - 5 * S.L.nu)
    (htreeR : R.smallTrees 2 R.L.deltaStar) (htreeS : S.smallTrees 2 S.L.deltaStar)
    (hζbR : boostC A * Real.log R.N ≤ R.N ^ (P.ζ - R.L.deltaStar - 2 * R.q.c))
    (hζbS : boostC A * Real.log S.N ≤ S.N ^ (P.ζ - S.L.deltaStar - 2 * S.q.c))
    (hdR : R.DeepSet H) (hdS : S.DeepSet H) :
    R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset := by
  ext l
  simp only [Finset.mem_sdiff, Set.mem_toFinset]
  constructor
  · intro ⟨hm, hnot⟩
    have hnd : ¬ l.IsDiag := (Finset.mem_filter.mp hm).2.1
    obtain ⟨i, j, hne, rfl⟩ := ends_of_not_diag hnd
    refine ⟨?_, hnot⟩
    by_cases hi : i ∈ H.verts
    · exact (R.not_marked_deep_incident sR tR hcR hνR hζR htreeR hζbR hdR hi hne hnot hm).elim
    · by_cases hj : j ∈ H.verts
      · have : s(i, j) = s(j, i) := Sym2.eq_swap
        rw [this] at hm hnot ⊢
        exact (R.not_marked_deep_incident sR tR hcR hνR hζR htreeR hζbR hdR hj hne.symm
          (by simpa [Sym2.eq_swap] using hnot) hm).elim
      · exact (R.marked_by_labels S hνR hx hi hj hne).1 hm
  · intro ⟨hm, hnot⟩
    have hnd : ¬ l.IsDiag := (Finset.mem_filter.mp hm).2.1
    obtain ⟨i, j, hne, rfl⟩ := ends_of_not_diag hnd
    refine ⟨?_, hnot⟩
    by_cases hi : i ∈ H.verts
    · exact (S.not_marked_deep_incident sS tS hcS hνS hζS htreeS hζbS hdS hi hne hnot hm).elim
    · by_cases hj : j ∈ H.verts
      · have : s(i, j) = s(j, i) := Sym2.eq_swap
        rw [this] at hm hnot ⊢
        exact (S.not_marked_deep_incident sS tS hcS hνS hζS htreeS hζbS hdS hj hne.symm
          (by simpa [Sym2.eq_swap] using hnot) hm).elim
      · exact (R.marked_by_labels S hνR hx hi hj hne).2 hm

/- Specializations to identical exterior phases. -/
theorem marked_sdiff_selected
    (sR : R.Stopped) (sS : S.Stopped)
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hN : R.N = S.N) (hL : R.L.nu = S.L.nu)
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i)
    (hεR : 2 * ε < 1 / 3 - 5 * R.L.nu) (hεS : 2 * ε < 1 / 3 - 5 * S.L.nu)
    (hζR : P.ζ < 1 / 3 - 5 * R.L.nu) (hζS : P.ζ < 1 / 3 - 5 * S.L.nu)
    (hζε : 2 * ε - α < P.ζ)
    (HR HS : Chart A) (hHR : HR.1.sub = H) (hHS : HS.1.sub = H)
    (hBR : R.Boundary P c B α ε HR) (hBS : S.Boundary P c B α ε HS) :
    R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset :=
  marked_sdiff_selected_labels R S sR sS hνR hνS hN hL (Trial.ext_init R S H.verts hx) hεR hεS hζR hζS
    hζε HR HS hHR hHS hBR hBS

theorem marked_sdiff_deep
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hcR : R.q.c ≤ 1 / 10) (hcS : S.q.c ≤ 1 / 10)
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hN : R.N = S.N) (hL : R.L.nu = S.L.nu)
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i)
    (hζR : P.ζ < 1 / 3 - 5 * R.L.nu) (hζS : P.ζ < 1 / 3 - 5 * S.L.nu)
    (htreeR : R.smallTrees 2 R.L.deltaStar) (htreeS : S.smallTrees 2 S.L.deltaStar)
    (hζbR : boostC A * Real.log R.N ≤ R.N ^ (P.ζ - R.L.deltaStar - 2 * R.q.c))
    (hζbS : boostC A * Real.log S.N ≤ S.N ^ (P.ζ - S.L.deltaStar - 2 * S.q.c))
    (hdR : R.DeepSet H) (hdS : S.DeepSet H) :
    R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset :=
  marked_sdiff_deep_labels R S sR sS tR tS hcR hcS hνR hνS hN hL (Trial.ext_init R S H.verts hx) hζR hζS
    htreeR htreeS hζbR hζbS hdR hdS

end
end NewtonI.Physical.Trial

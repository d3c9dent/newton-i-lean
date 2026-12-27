import NewtonI.Outside.Marked
import NewtonI.Outside.Setup
import NewtonI.Append.Relative
import CoulombR3.Section3.ExternalSelected

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Append
open CoulombR3.Section3 CoulombR3.Section3.Exterior
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A) (S : Trial A)
variable {P : Ranks} {H : (Complete A.n).Subgraph} {c B α ε : ℝ}

/-- Crossing and missing internal edges of a selected graph stay below the cap. -/
lemma selected_missing_weight
    (hN : 1 < R.N) (hα : 0 < α) (hζ : 2 * ε < P.ζ)
    (Hch : Chart A) (hsub : Hch.1.sub = H)
    (hB : R.Boundary P c B α ε Hch)
    {i j : Fin A.n} (hi : i ∈ H.verts) (hne : i ≠ j)
    (hnot : s(i, j) ∉ H.edgeSet) :
    R.eventW s(i, j) ≤ R.N ^ P.ζ := by
  by_cases hj : j ∈ H.verts
  · have ht : touching29 Hch.1.sub s(i, j) := by
      refine ⟨?_, i, j, rfl, by simpa [hsub] using hi, (SimpleGraph.top_adj _ _).2 hne⟩
      intro he
      exact hnot (by simpa [hsub] using he)
    have hin : ∀ x ∈ s(i, j), x ∈ Hch.1.sub.verts := by
      intro x hx
      have : x = i ∨ x = j := by simpa [Sym2.mem_iff] using hx
      rcases this with rfl | rfl
      · simpa [hsub] using hi
      · simpa [hsub] using hj
    have hmin := (hB.2 s(i, j) ht).1 hin
    have hlt : R.N ^ (2 * ε - α) < R.N ^ P.ζ :=
      Real.rpow_lt_rpow_of_exponent_lt hN (by linarith)
    have hneCap : min (R.eventW s(i, j)) (R.N ^ P.ζ) ≠ R.N ^ P.ζ := by
      intro heq
      exact hlt.not_ge (heq ▸ hmin)
    have hw : R.eventW s(i, j) ≤ R.N ^ (2 * ε - α) := by
      have : min (R.eventW s(i, j)) (R.N ^ P.ζ) = R.eventW s(i, j) :=
        min_eq_left (le_of_not_ge fun hle => hneCap (min_eq_right hle))
      simpa [this] using hmin
    exact hw.trans (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith))
  · have hw := R.cross_weight_of_boundary (P := P) (c := c) (B := B) (α := α)
      Hch hsub hB hi hj
    exact hw.trans (Real.rpow_le_rpow_of_exponent_le hN.le hζ.le)

/-- `Selected` and a boundary chart with the same subgraph give the four
selected certificates used by the exterior expansion. -/
theorem selected_certificate
    (hN : 1 < R.N) (hα : 0 < α) (hζ : 2 * ε < P.ζ)
    (sel : Selected P.K P.g P.r P.δ α ε P.ζ c B R.N
      (R.marked P.ν) H R.eventW R.partW)
    (Hch : Chart A) (hsub : Hch.1.sub = H)
    (hB : R.Boundary P c B α ε Hch) :
    R.rankControl P c B ∧ H.Connected ∧
      CoulombR3.Section3.exteriorRank (R.marked P.ν) H < P.g ∧
      Witness P.K P.r P.δ R.N (R.N ^ P.ζ) c B α ε H
        (R.marked P.ν) R.eventW R.partW := by
  obtain ⟨hrankSum, J, hJH, hpos, hstamp, hsize, hext⟩ := sel
  have hW : R.paperWeight P c B =
      weightP (G := (⊤ : SimpleGraph (Fin A.n))) (R.N ^ P.ζ) c B (Real.log R.N)
        R.eventW R.partW := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    change rankSum (R.marked P.ν) (R.paperWeight P c B) j ≤
      R.N ^ rankThreshold P.K P.δ j
    exact hrankSum j hj
  · change H.Connected
    rw [← hJH]
    exact J.2
  · have hrk : CoulombR3.Section3.exteriorRank (R.marked P.ν) H =
        stampedRank (R.marked P.ν) J.1 := by
      rw [← hJH]
      rfl
    rwa [hrk]
  · refine ⟨?_, J, hJH, ?_, ?_, ?_⟩
    · intro i j hi hne hnot
      exact R.selected_missing_weight hN hα hζ Hch hsub hB hi hne hnot
    · simpa [hW] using hpos
    · simpa using hsize
    · intro j hj
      simpa [hW] using hext j hj

/-- Exterior initial phases determine the binary status of exterior edges. -/
lemma binary_exterior
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i)
    {i j : Fin A.n} (hi : i ∉ H.verts) (hj : j ∉ H.verts) (hne : i ≠ j) :
    s(i, j) ∈ R.binarySet ↔ s(i, j) ∈ S.binarySet := by
  have hlab := edge_pair R.thre hne
  rcases Edge.orientation hne with hor | hor
  · have hxl : R.P.x (R.label s(i, j)).l = S.P.x (R.label s(i, j)).l := by
      simp [label, hlab, hor.1, hx i hi]
    have hxr : R.P.x (R.label s(i, j)).r = S.P.x (R.label s(i, j)).r := by
      simp [label, hlab, hor.2, hx j hj]
    simpa [binarySet, label_eq R S] using R.tiny_iff_of_init S hxl hxr
  · have hxl : R.P.x (R.label s(i, j)).l = S.P.x (R.label s(i, j)).l := by
      simp [label, hlab, hor.1, hx j hj]
    have hxr : R.P.x (R.label s(i, j)).r = S.P.x (R.label s(i, j)).r := by
      simp [label, hlab, hor.2, hx i hi]
    simpa [binarySet, label_eq R S] using R.tiny_iff_of_init S hxl hxr

lemma binary_by_labels (hx : R.ExteriorLabels S H.verts)
    {i j : Fin A.n} (hi : i ∉ H.verts) (hj : j ∉ H.verts) (hne : i ≠ j) :
    s(i,j) ∈ R.binarySet ↔ s(i,j) ∈ S.binarySet := by
  have m := hx.on_pair hi hj hne
  exact (hx.at_edge m.1 m.2).2.1

/-- Selected histories agree on binary status of every non-diagonal edge
outside the measured graph. -/
theorem binary_sdiff_selected_labels
    (sR : R.Stopped) (sS : S.Stopped)
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hx : R.ExteriorLabels S H.verts)
    (hεR : 2 * ε < 1 / 3 - 5 * R.L.nu) (hεS : 2 * ε < 1 / 3 - 5 * S.L.nu)
    (hζR : P.ζ < 1 / 3 - 5 * R.L.nu) (hζS : P.ζ < 1 / 3 - 5 * S.L.nu)
    (hζε : 2 * ε - α < P.ζ)
    (HR HS : Chart A) (hHR : HR.1.sub = H) (hHS : HS.1.sub = H)
    (hBR : R.Boundary P c B α ε HR) (hBS : S.Boundary P c B α ε HS) :
    ∀ e, ¬ e.IsDiag → e ∉ H.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet) := by
  intro e hd hnot
  obtain ⟨i, j, hne, rfl⟩ := ends_of_not_diag hd
  by_cases hi : i ∈ H.verts <;> by_cases hj : j ∈ H.verts
  · have hR := R.not_marked_internal_boundary sR hνR hζR hζε HR hHR hBR hi hj hne hnot
    have hS := S.not_marked_internal_boundary sS hνS hζS hζε HS hHS hBS hi hj hne hnot
    constructor
    · intro hb; exact (R.not_binary_of_not_marked hνR hd hR hb).elim
    · intro hb; exact (S.not_binary_of_not_marked hνS hd hS hb).elim
  · have hR := R.not_marked_cross_boundary sR hνR hεR HR hHR hBR hi hj
    have hS := S.not_marked_cross_boundary sS hνS hεS HS hHS hBS hi hj
    constructor
    · intro hb; exact (R.not_binary_of_not_marked hνR hd hR hb).elim
    · intro hb; exact (S.not_binary_of_not_marked hνS hd hS hb).elim
  · have hswap : s(i, j) = s(j, i) := Sym2.eq_swap
    have hd' : ¬ s(j, i).IsDiag := by rwa [← hswap]
    have hR := R.not_marked_cross_boundary sR hνR hεR HR hHR hBR hj hi
    have hS := S.not_marked_cross_boundary sS hνS hεS HS hHS hBS hj hi
    constructor
    · intro hb
      have : s(j, i) ∈ R.binarySet := by rwa [← hswap]
      exact (R.not_binary_of_not_marked hνR hd' hR this).elim
    · intro hb
      have : s(j, i) ∈ S.binarySet := by rwa [← hswap]
      exact (S.not_binary_of_not_marked hνS hd' hS this).elim
  · exact R.binary_by_labels S hx hi hj hne

/-- Deep histories agree on binary status of every non-diagonal edge
outside the measured graph. -/
theorem binary_sdiff_deep_labels
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hcR : R.q.c ≤ 1 / 10) (hcS : S.q.c ≤ 1 / 10)
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hx : R.ExteriorLabels S H.verts)
    (hζR : P.ζ < 1 / 3 - 5 * R.L.nu) (hζS : P.ζ < 1 / 3 - 5 * S.L.nu)
    (htreeR : R.smallTrees 2 R.L.deltaStar) (htreeS : S.smallTrees 2 S.L.deltaStar)
    (hζbR : boostC A * Real.log R.N ≤ R.N ^ (P.ζ - R.L.deltaStar - 2 * R.q.c))
    (hζbS : boostC A * Real.log S.N ≤ S.N ^ (P.ζ - S.L.deltaStar - 2 * S.q.c))
    (hdR : R.DeepSet H) (hdS : S.DeepSet H) :
    ∀ e, ¬ e.IsDiag → e ∉ H.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet) := by
  intro e hd hnot
  obtain ⟨i, j, hne, rfl⟩ := ends_of_not_diag hd
  by_cases hi : i ∈ H.verts
  · have hR := R.not_marked_deep_incident sR tR hcR hνR hζR htreeR hζbR hdR hi hne hnot
    have hS := S.not_marked_deep_incident sS tS hcS hνS hζS htreeS hζbS hdS hi hne hnot
    constructor
    · intro hb; exact (R.not_binary_of_not_marked hνR hd hR hb).elim
    · intro hb; exact (S.not_binary_of_not_marked hνS hd hS hb).elim
  · by_cases hj : j ∈ H.verts
    · have hswap : s(i, j) = s(j, i) := Sym2.eq_swap
      have hd' : ¬ s(j, i).IsDiag := by rwa [← hswap]
      have hnot' : s(j, i) ∉ H.edgeSet := by rwa [← hswap]
      have hR := R.not_marked_deep_incident sR tR hcR hνR hζR htreeR hζbR hdR hj hne.symm
        hnot'
      have hS := S.not_marked_deep_incident sS tS hcS hνS hζS htreeS hζbS hdS hj hne.symm
        hnot'
      constructor
      · intro hb
        have : s(j, i) ∈ R.binarySet := by rwa [← hswap]
        exact (R.not_binary_of_not_marked hνR hd' hR this).elim
      · intro hb
        have : s(j, i) ∈ S.binarySet := by rwa [← hswap]
        exact (S.not_binary_of_not_marked hνS hd' hS this).elim
    · exact R.binary_by_labels S hx hi hj hne

/- Specializations to identical exterior phases. -/
theorem binary_sdiff_selected
    (sR : R.Stopped) (sS : S.Stopped)
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i)
    (hεR : 2 * ε < 1 / 3 - 5 * R.L.nu) (hεS : 2 * ε < 1 / 3 - 5 * S.L.nu)
    (hζR : P.ζ < 1 / 3 - 5 * R.L.nu) (hζS : P.ζ < 1 / 3 - 5 * S.L.nu)
    (hζε : 2 * ε - α < P.ζ)
    (HR HS : Chart A) (hHR : HR.1.sub = H) (hHS : HS.1.sub = H)
    (hBR : R.Boundary P c B α ε HR) (hBS : S.Boundary P c B α ε HS) :
    ∀ e, ¬ e.IsDiag → e ∉ H.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet) :=
  binary_sdiff_selected_labels R S sR sS hνR hνS (Trial.ext_init R S H.verts hx) hεR hεS hζR hζS hζε HR
    HS hHR hHS hBR hBS

theorem binary_sdiff_deep
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hcR : R.q.c ≤ 1 / 10) (hcS : S.q.c ≤ 1 / 10)
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i)
    (hζR : P.ζ < 1 / 3 - 5 * R.L.nu) (hζS : P.ζ < 1 / 3 - 5 * S.L.nu)
    (htreeR : R.smallTrees 2 R.L.deltaStar) (htreeS : S.smallTrees 2 S.L.deltaStar)
    (hζbR : boostC A * Real.log R.N ≤ R.N ^ (P.ζ - R.L.deltaStar - 2 * R.q.c))
    (hζbS : boostC A * Real.log S.N ≤ S.N ^ (P.ζ - S.L.deltaStar - 2 * S.q.c))
    (hdR : R.DeepSet H) (hdS : S.DeepSet H) :
    ∀ e, ¬ e.IsDiag → e ∉ H.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet) :=
  binary_sdiff_deep_labels R S sR sS tR tS hcR hcS hνR hνS (Trial.ext_init R S H.verts hx) hζR hζS htreeR
    htreeS hζbR hζbS hdR hdS

end
end NewtonI.Physical.Trial

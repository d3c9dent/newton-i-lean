import NewtonI.Cycles.Large

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Sync SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {l : PairId A.n}
variable {ζ a b δ : ℝ} {r g : ℕ} {G : SimpleGraph (Fin A.n)} {D H : G.Subgraph}

variable (S : Trial A) {i : Fin A.n} {m : PairId A.n} {k c d : ℝ}

lemma touch_key (hi : i ∈ key e) : e.touch i := Sym2.mem_iff.mp hi

lemma meet_label (h : ¬ l.IsDiag) (g : ¬ m.IsDiag) (u : Words.Route.meet l m) :
    (R.label l).Adj (R.label m) := by
  obtain ⟨ne,i,hi,hj⟩ := u
  have he : key (R.label l) = l := edge_spec R.thre h
  have hf : key (R.label m) = m := edge_spec R.thre g
  exact Edge.adj_iff.mpr ⟨fun p => ne (he.symm.trans ((congrArg key p).trans hf)),i,
    touch_key (by rwa [he]),touch_key (by rwa [hf])⟩

lemma binary_disjoint : Disjoint R.binarySet (R.regularSet S) :=
  Set.disjoint_left.mpr fun _ hx hy => hy.2 hx

lemma hot_conflict (s : R.Stopped) (hb : R.P.tiny e) (h : R.G.angle R.L f) (ha : e.Adj f) :
    False := by
  have small := (R.proposition_local s).neighbors f h e (R.adj.mpr ha.symm)
  have gap : R.L.lamStar < 1/3-5*R.L.nu := by
    have hl := R.L.hlamStar_lt
    norm_num at hl
    linarith [R.L.hnu_lt,R.L.hlamStar_lo]
  exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one gap).not_ge ((R.binary_start hb).trans small)

variable {R S}
namespace WordData
variable (w : R.WordData S k c d)
include w

lemma hot_local (hagree : l ∈ R.binarySet ↔ l ∈ S.binarySet)
    (h : l ∉ R.regularSet S) :
    R.P.tiny (R.label l) ∨ R.G.angle R.L (R.label l) := by
  by_cases hb : l ∈ R.binarySet
  · exact .inl hb
  have hg : l ∉ S.binarySet := mt hagree.2 hb
  have u := R.exception S w.left w.right w.rl w.rr w.same hb hg h
  exact .inr ⟨u.1.1,u.2.2.1⟩

lemma hot (he : R.binarySet = S.binarySet) (h : l ∉ R.regularSet S) :
    R.P.tiny (R.label l) ∨ R.G.angle R.L (R.label l) :=
  w.hot_local (by simp [he]) h

theorem matching_local (H₀ : G.Subgraph)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H₀.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (D : G.Subgraph) (hd : Disjoint H₀.edgeSet D.edgeSet) :
    IsMatching Words.Route.meet (D.edgeSet \ R.regularSet S) := by
  intro l hl m hm ha
  have hld : ¬ l.IsDiag := G.not_isDiag_of_mem_edgeSet (D.edgeSet_subset hl.1)
  have hmd : ¬ m.IsDiag := G.not_isDiag_of_mem_edgeSet (D.edgeSet_subset hm.1)
  have hlH : l ∉ H₀.edgeSet := Set.disjoint_right.mp hd hl.1
  have hmH : m ∉ H₀.edgeSet := Set.disjoint_right.mp hd hm.1
  have hv := R.meet_label hld hmd ha
  rcases w.hot_local (hagree l hld hlH) hl.2 with h|h
    <;> rcases w.hot_local (hagree m hmd hmH) hm.2 with g|g
  · exact R.external_pair h hv g
  · exact R.hot_conflict w.left h g hv
  · exact R.hot_conflict w.left g h hv.symm
  exact (R.proposition_local w.left).angle _ h _ g (R.adj.mpr hv)

theorem matching (he : R.binarySet = S.binarySet) (H : G.Subgraph) :
    IsMatching Words.Route.meet (H.edgeSet \ R.regularSet S) := by
  intro l hl m hm ha
  have hv := R.meet_label (G.not_isDiag_of_mem_edgeSet (H.edgeSet_subset hl.1))
    (G.not_isDiag_of_mem_edgeSet (H.edgeSet_subset hm.1)) ha
  rcases w.hot he hl.2 with h|h <;> rcases w.hot he hm.2 with g|g
  · exact R.external_pair h hv g
  · exact R.hot_conflict w.left h g hv
  · exact R.hot_conflict w.left g h hv.symm
  exact (R.proposition_local w.left).angle _ h _ g (R.adj.mpr hv)

end WordData

end
end NewtonI.Physical.Trial

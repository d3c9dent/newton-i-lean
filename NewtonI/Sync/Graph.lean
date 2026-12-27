import NewtonI.Sync.Labels

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

/-- Passage from increasing pairs to the unordered pairs of the graph library.
Positive stamps are shifted down by one to use Fin (blockCount N). -/
abbrev label (l : PairId A.n) := edge R.thre l
abbrev eventW (l : PairId A.n) := R.G.w (R.label l)
abbrev partW (l : PairId A.n) (i : Fin (blockCount R.N)) :=
  (R.G.extra (R.label l)).stamp (i.val+1)
abbrev eventQ (l : PairId A.n) := R.quant (R.label l)
abbrev eventH (l : PairId A.n) := R.G.h (R.label l)
abbrev eventT (l : PairId A.n) := R.G.τ (R.label l)
def marked (ν : ℝ) := Finset.univ.filter (fun l : PairId A.n =>
  ¬l.IsDiag ∧ R.G.Q (R.label l) ≤ R.N^(-(1/3:ℝ)+ν))

lemma event_pair (h : i ≠ j) : R.eventW s(i,j) = R.w i j := by
  rw [eventW,label,edge_pair R.thre h,w,Mask.value _ h]

lemma event_pos (l : PairId A.n) : 0 < R.eventW l := R.G.ww _
lemma part_nn (l : PairId A.n) (i : Fin (blockCount R.N)) : 0 ≤ R.partW l i :=
  (R.G.extra _).ω.block_nonneg _ _ _
lemma part_sum (l : PairId A.n) : (∑ i, R.partW l i) = R.eventW l :=
  (sum_stamps (m:=blockCount R.N) (R.G.extra (R.label l)).stamp).trans
    (R.G.extra _).sum_stamp

lemma event_mono (l : PairId A.n) : Monotone (R.eventQ l) :=
  (R.G.extra _).quantile_mono

def cycleSafe (k : ℕ) (a b : ℝ) :=
  ¬ Sync.Test (· < ·) ⊤ R.eventQ R.eventW k (R.N^(-a)) (R.N^b) (R.N^(-2*a))

abbrev span (S : Finset (PairId A.n)) :=
  Metric.diam (⋃ e ∈ S, Icc (R.eventQ e (1/4)) (R.eventQ e (3/4)))

theorem lemma_span {D : SimpleGraph (Fin A.n)} {S : Finset (PairId A.n)}
    (h : Sync.loopSet D S) :
    ∃ e ∈ S, ∃ f ∈ S, e ≠ f ∧
      ((∀ te ∈ quantileInterval R.eventQ e (1 / 10) (1 / 5),
        ∀ tf ∈ quantileInterval R.eventQ f (1 / 2) (3 / 5), R.span S / 3 ≤ tf - te) ∨
       (∀ te ∈ quantileInterval R.eventQ e (4 / 5) (9 / 10),
        ∀ tf ∈ quantileInterval R.eventQ f (2 / 5) (1 / 2), R.span S / 3 ≤ te - tf)) := by
  have hs : S.Nonempty := Finset.card_pos.mp (by have := Sync.loop_card h; omega)
  rw [span,Sync.span_diam R.eventQ R.event_mono S hs]
  exact Sync.lemma_2_10_span R.eventQ R.event_mono S h

end
end NewtonI.Physical.Trial

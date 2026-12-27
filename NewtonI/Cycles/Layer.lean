import NewtonI.Cycles.Exclude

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

open CoulombR3.Section3 Words

abbrev heavyList (D : G.Subgraph) (ζ : ℝ) :=
  cyclic (above D.spanningCoe R.eventW (R.N^ζ))

lemma on_list (hh : l ∈ R.heavyList D ζ) : l ∈ support D ∧ R.N^ζ < R.eventW l := by
  obtain ⟨J,hj,hl⟩ := cyclic_iff.mp hh
  have hv := mem_above.mp (Cycles.edge_mem hj hl)
  rw [Subgraph.edgeSet_spanningCoe] at hv
  exact ⟨(Set.Finite.mem_toFinset _).mpr hv.1,hv.2⟩

lemma part_fn : (fun l => ∑ j, R.partW l j) = R.eventW := funext R.part_sum

namespace CycleData
variable {R}
variable (t : R.CycleData g ζ δ a b) (s : R.Stopped) (F : Frame D H R.binarySet)
  (hr : graphNullity D.spanningCoe ≤ r)

include s t hr in
lemma counts : (R.heavyList D ζ).card ≤ r*size g b := by
  obtain ⟨E,he⟩ := sorted_exists D.spanningCoe (fun _ => (0:ℝ))
  obtain ⟨J,hj⟩ := shortest_exists (Sync.gap ((fun _ => (0:ℝ)) ∘ E)) r
  exact (R.lemma_lags s t.cutoff t.small t.pos t.tiny t.first t.gap t.low g t.pay
    t.tree t.safe he hr hj).1

include s t hr in
lemma law : LagLaw D R.eventW R.eventH R.eventT r (R.N^ζ) (R.heavyList D ζ) := by
  intro n z E ho J hj
  exact (R.lemma_lags s t.cutoff t.small t.pos t.tiny t.first t.gap t.low g t.pay
    t.tree t.safe ho hr hj).2

def layer (t : R.CycleData g ζ δ a b) (s : R.Stopped) (F : Frame D H R.binarySet)
    (hr : graphNullity D.spanningCoe ≤ r) :
    Layer D H r (size g b) (blockCount (A.n:ℝ)) (R.N^ζ) where
  w := R.partW
  h := R.eventH
  τ := R.eventT
  U := R.heavyList D ζ
  nn := R.part_nn
  sub := fun _ hl => (R.on_list hl).1
  count := t.counts s hr
  pos := fun _ _ => R.G.hh _
  lag := by
    have he : (fun l => ∑ j : Fin (blockCount (A.n:ℝ)), R.partW l j) = R.eventW := R.part_fn
    rw [he]
    intro n z E ho J hj
    exact t.law s hr z E ho J hj
  cap := by
    have he : (fun l => ∑ j : Fin (blockCount (A.n:ℝ)), R.partW l j) = R.eventW := R.part_fn
    rw [he]
    exact t.cap s F
  binary := by
    intro l hl
    let : DecidableEq (Fin A.n) := fun _ _ => Classical.propDecidable _
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hl
    exact (R.heavy_binary ((F.outside l h₁).mp h₂)).trans_eq (R.part_sum l).symm

lemma realLayer : R.RealLayer (t.layer s F hr) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro l h
  apply (R.G.classification R.L R.ready.sizes.1 s.tests).1
  exact (Real.rpow_le_rpow_of_exponent_le R.one
    (show 2*R.L.lam ≤ ζ by linarith [R.L.hlam_pos,t.cutoff])).trans
      (R.on_list (D:=D) (ζ:=ζ) h).2.le

end CycleData

end
end NewtonI.Physical.Trial

import CoulombR3.Section3.MomentDelay
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}

open Reduction.Blocks
variable {H : Full n} {C : Finset (Sym2 H.verts)} {j : Sym2 H.verts} {a v K : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {k : ℕ}

def edge (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  labels hn hc ∘ embedEdge H

def clocks (B : ExtendedBackground) (A : ℝ) (H : Full n) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) := qtime B A (labels hn hc) ∘ embedEdge H

structure Chord (B : ExtendedBackground) (A a : ℝ) (H : Full n) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (C : Finset (Sym2 H.verts)) (j : Sym2 H.verts) : Prop where
  mem : j ∈ C
  loop : loopSet H.coe C
  heavy : P.N^(-a) < Pins.weight B A (edge H hn hc j)
  least : ∀ i ∈ C, i ≠ j → Pins.weight B A (edge H hn hc j) ≤ Pins.weight B A (edge H hn hc i)
  span : cycleSpan (clocks B A H hn hc) C ⟨j,mem⟩ * Pins.weight B A (edge H hn hc j) ≤ P.N^(-2*a)

lemma loop_near {V : Type} [Fintype V] {G : SimpleGraph V} {C : Finset (Sym2 V)}
    {x y : V} (h : loopSet G C) (m : s(x,y) ∈ C) :
    ∃ w, s(y,w) ∈ C ∧ s(y,w) ≠ s(x,y) ∧ x ≠ y ∧ y ≠ w := by
    obtain ⟨z,q,hq,rfl⟩ := h
    let S := q.toSubgraph.spanningCoe
    have es : S.edgeSet = q.edgeSet := by
      unfold S; rw [Subgraph.edgeSet_spanningCoe,Walk.edgeSet_toSubgraph]
    have keep : ∀ i ∈ q.edges, i ∈ S.edgeSet := by rw [es]; exact fun _ h => h
    have loop : loopSet S q.edges.toFinset := ⟨_,q.transfer S keep,hq.transfer _,by rw [Walk.edges_transfer]⟩
    obtain ⟨w,h,ne,_⟩ := Reduction.cyclic_neighbor (cyclic_iff.mpr
      (show ∃ U, loopSet S U ∧ s(x,y) ∈ U from ⟨_,loop,m⟩))
    have adj : S.Adj x y := keep _ (List.mem_toFinset.mp m)
    exact ⟨w,List.mem_toFinset.mpr ((Set.ext_iff.mp es _).mp h),ne,adj.ne,h.ne⟩

lemma loop_in {V : Type} [Fintype V] {G : SimpleGraph V} {C : Finset (Sym2 V)}
    {i : Sym2 V} (h : loopSet G C) (m : i ∈ C) : i ∈ G.edgeSet := by
  obtain ⟨_,q,_,rfl⟩ := h
  exact q.edges_subset_edgeSet (List.mem_toFinset.mp m)

lemma beside (h : loopSet H.coe C) (m : j ∈ C) :
    ∃ i ∈ C, i ≠ j ∧ (edge H hn hc j).Adj (edge H hn hc i) := by
  induction j using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨w,mw,ne,adj,h⟩ := loop_near h m
    refine ⟨s(y,w),mw,ne,?_⟩
    exact shared hn hc (fun eq => adj (Subtype.ext eq)) (fun eq => h (Subtype.ext eq))
      (fun eq => ne (embed_inj H eq))

namespace Chord
variable (ch : Chord B A a H hn hc C j)
include ch

lemma adj (L : Lane P B u p A d M) (r : Alignment P B u p A K) :
    ¬ matched B u p (edge H hn hc j) := by
  intro m
  obtain ⟨i,hi,ne,adj⟩ := beside (hn:=hn) (hc:=hc) ch.loop ch.mem
  obtain ⟨F,hf,θ⟩ := Lane.has_peak _ m
  have z := L.tests.angular_neighbors _ F (by rw [L.shared]; exact hf) θ _ adj
  exact (not_le.mpr (r.high _ m)) ((ch.least _ hi ne).trans z)

lemma lag (L : Lane P B u p A d M) {i : Sym2 H.verts} (m : i ∈ C) (ne : i ≠ j) :
    Lag B A a (cycleSpan (clocks B A H hn hc) C ⟨j,ch.mem⟩)
      (edge H hn hc j) (edge H hn hc i) := by
  let q := clocks B A H hn hc
  have mono (f) : Monotone (q f) := (L.table.law (edge H hn hc f)).mono P.t₁
  have hC : C.Nonempty := ⟨j,ch.mem⟩
  have ej := (span_controls mono hC ch.mem).2
  have gap (y : ℝ) (h : y ∈ mid B A (edge H hn hc i)) :
      |y-middle B A (edge H hn hc j)| ≤ cycleSpan q C hC := by
    change y ∈ Icc (q i (1/4)) (q i (3/4)) at h
    have l : cycleLeft q C hC ≤ q i (1/4) := Finset.inf'_le _ m
    have r : q i (3/4) ≤ cycleRight q C hC := Finset.le_sup' (fun f => q f (3/4)) m
    change |y-q j (1/2)| ≤ cycleRight q C hC - cycleLeft q C hC
    rw [abs_le]
    constructor <;> linarith only [l,r,h.1,h.2,ej.1,ej.2]
  exact ⟨ch.heavy,ch.least _ m ne,ch.span,gap _ (middle_mem L.table _).2.1,
    gap,(span_controls mono hC m).1⟩

lemma inside {i : Sym2 H.verts} (m : i ∈ C) : embedEdge H i ∈ H.edgeSet := by
  have s := loop_in ch.loop m
  induction i using Sym2.inductionOn with
  | _ x y => exact s
end Chord

end
end CoulombR3.Section3.PinMoment

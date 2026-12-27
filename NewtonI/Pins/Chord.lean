import NewtonI.Pins.Median
import CoulombR3.Section3.MomentChord

/-! Geometry of a single Newtonian synchronized fundamental cycle.
No equality of event weights or of the two clocks is used. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace SyncPin
variable {A : Cover.Family} {R S : Trial A} {H : (Complete A.n).Subgraph}
  {C : Finset (Sym2 H.verts)} {e f : Sym2 H.verts} {bg : Background}
  {i j : ℕ} {a t : ℝ}

abbrev edgeOf (R : Trial A) (H : (Complete A.n).Subgraph) (e : Sym2 H.verts) :=
  R.label (embedEdge H e)
abbrev clocks (R : Trial A) (H : (Complete A.n).Subgraph) := R.eventQ ∘ embedEdge H
abbrev W (R : Trial A) (H : (Complete A.n).Subgraph) := R.eventW ∘ embedEdge H

structure Chord (R : Trial A) (H : (Complete A.n).Subgraph)
    (C : Finset (Sym2 H.verts)) (e : Sym2 H.verts) (a : ℝ) : Prop where
  mem : e ∈ C
  loop : loopSet H.coe C
  heavy : R.N ^ (-a) < W R H e
  least : ∀ f ∈ C, W R H e ≤ W R H f
  span : cycleSpan (clocks R H) C ⟨e,mem⟩ * W R H e ≤ R.N ^ (-(2*a))

namespace Chord
variable (p : Chord R H C e a)
include p

abbrev delay (p : Chord R H C e a) := cycleSpan (clocks R H) C ⟨e,p.mem⟩

lemma inside (m : f ∈ C) : embedEdge H f ∈ H.edgeSet :=
  embed_mem_edgeSet (loopSet_subset_edgeSet p.loop _ m)

lemma beside :
    ∃ f ∈ C, R.G.adj (edgeOf R H e) (edgeOf R H f) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨z,mz,ne,h,k⟩ := PinMoment.loop_near p.loop p.mem
    exact ⟨s(y,z),mz,Forest.shared R (fun eq => h (Subtype.ext eq))
      (fun eq => k (Subtype.ext eq)) (fun eq => ne (embed_inj H eq))⟩

lemma not_angle (s : R.Stopped) (b : R.PinFacts bg i) :
    ¬ R.G.angle (pinParam bg i) (edgeOf R H e) := by
  intro h
  obtain ⟨f,hf,adj⟩ := p.beside
  have l := R.angle_weight_lower s (b.angle h)
  have u := (R.proposition_local s).neighbors _ (b.angle h) _ adj
  exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one
    R.L.one_sub_three_chi_sub_two_thirds_gt_lamStar).not_ge
    ((l.trans (p.least _ hf)).trans u)

lemma width (m : f ∈ C) :
    R.quant (edgeOf R H f) (3/4) - R.quant (edgeOf R H f) (1/4) ≤ p.delay :=
  (span_controls (q:=clocks R H) (fun g => R.event_mono (embedEdge H g)) ⟨e,p.mem⟩ m).1

lemma medRange (m : f ∈ C) :
    R.middle (edgeOf R H f) ∈ Icc (cycleLeft (clocks R H) C ⟨e,p.mem⟩)
      (cycleRight (clocks R H) C ⟨e,p.mem⟩) :=
  (span_controls (q:=clocks R H) (fun g => R.event_mono (embedEdge H g)) ⟨e,p.mem⟩ m).2

lemma delay_nn : 0 ≤ p.delay :=
  sub_nonneg.mpr ((p.medRange p.mem).1.trans (p.medRange p.mem).2)

lemma delay_le : p.delay ≤ R.N ^ (-a) := by
  have pos := Real.rpow_pos_of_pos R.nn (-a)
  refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left p.heavy.le p.delay_nn).trans
    (p.span.trans_eq ?_)) pos
  rw [← Real.rpow_add R.nn]
  congr 1
  ring

lemma med_diff (m : f ∈ C) :
    |R.medianPin (edgeOf R H f) - R.medianPin (edgeOf R H e)| ≤ p.delay := by
  have l := p.medRange m
  have u := p.medRange p.mem
  refine (positive_contract _ _).trans (abs_le.mpr ⟨?_, sub_le_sub l.2 u.1⟩)
  rw [_root_.neg_le]
  rw [neg_sub]
  exact sub_le_sub u.2 l.1

lemma heavy_all (m : f ∈ C) (ha : a ≤ 1/10) :
    R.N ^ (-(1:ℝ)/10) ≤ R.G.w (edgeOf R H f) := by
  refine (Real.rpow_le_rpow_of_exponent_le R.one ?_).trans
    (p.heavy.le.trans (p.least f m))
  linarith only [ha]

lemma width_bound (m : f ∈ C) (s : R.Stopped) (ha : a ≤ 1/10)
    (iso : R.G.isolated R.L (edgeOf R H f)) :
    R.G.h (edgeOf R H f) ≤ R.K * p.delay :=
  (R.central_span s iso (p.heavy_all m ha)).2.trans
    (mul_le_mul_of_nonneg_left (p.width m) (by linarith only [R.sync_large]))

end Chord
end SyncPin
end
end NewtonI.Physical

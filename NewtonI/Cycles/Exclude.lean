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

namespace CycleData
variable {R}
variable (t : R.CycleData g ζ δ a b)
include t

lemma paid : 1+δ ≤ ((size g b-1:ℕ):ℝ)*ζ := by
  have hu := R.L.hlam_pos
  have hl : b ≤ ζ := by linarith [t.low,t.cutoff]
  have hz : 0 < ζ := t.first.trans_le (t.gap.le.trans hl)
  have hv : 10^4*((g:ℝ)+1)^2 ≤ (size g b:ℝ)*b :=
    (div_le_iff₀ (t.first.trans t.gap)).mp (Nat.le_ceil _)
  have hi : 10000 ≤ (size g b:ℝ)*ζ := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) g,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (size g b))]
  have hj : (size g b:ℝ) ≤ ((size g b-1:ℕ):ℝ)+1 :=
    by exact_mod_cast (show size g b ≤ (size g b-1)+1 by omega)
  linarith [mul_le_mul_of_nonneg_right hj hz.le,t.tiny,t.small]

theorem no_binary (s : R.Stopped) (h : l ∈ cyclic (above G R.eventW (R.N^ζ))) :
    l ∉ R.binarySet := by
  intro hb
  obtain ⟨T,ht,he⟩ := cyclic_iff.mp h
  obtain ⟨hu,hw⟩ := loop_above ht
  have hl : b ≤ ζ := by linarith [t.low,t.cutoff,R.L.hlam_pos]
  have hz : 0 < ζ := t.first.trans_le (t.gap.le.trans hl)
  have hn := loop_small R.G.N_one hz (by linarith [t.pos]) t.paid _ t.tree
    T (loop_mono le_top hu) hw
  have hm : T.Nonempty := ⟨l,he⟩
  have h₁ : 1 ≤ cycleMinWeight R.eventW T hm :=
    Finset.le_inf' hm R.eventW fun i hi => (Real.one_le_rpow R.one hz.le).trans (hw i hi).le
  have h₂ := (R.span_binary s hb t.pay t.cutoff (hw l he)).trans_le
    (span_controls R.event_mono hm he).1
  exact t.safe ⟨T,loop_mono le_top hu,hm,h₂.trans_le (le_mul_of_one_le_right
    (cycleSpan_nonneg _ R.event_mono _ _) h₁),Or.inl ⟨hn.le,fun i hi =>
      (Real.rpow_le_rpow_of_exponent_le R.one hl).trans_lt (hw i hi)⟩⟩

/-- Inserting the visited binaries preserves the cap, even if D is disconnected. -/
theorem cap (s : R.Stopped) (F : Words.Frame D H R.binarySet) :
    capFactor (R.N^ζ) R.eventW D = capFactor (R.N^ζ) R.eventW H :=
  Cycles.cap F _ (fun _ => (R.event_pos _).le) (Real.rpow_pos_of_pos R.nn _)
    (fun _ hl => t.no_binary s hl)

end CycleData

end
end NewtonI.Physical.Trial

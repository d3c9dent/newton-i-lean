import NewtonI.Binary.Sample

/-! Newton-I, l:binaryvolume. On one symmetric Borel initial-data event
the full comparison for every eligible pair solves the uncut attractive
equations, including their initial data. -/
open MeasureTheory Set Metric Function Filter
open scoped Topology ENNReal Classical
open CoulombR3.Section1
namespace NewtonI
open Particles Binary
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
variable {n : ℕ} {b M T : ℝ}

namespace Binary
structure Survives (D : Setup) (n : ℕ) (b M : ℝ) (x : Two) : Prop where
  initial : D.trace x 0 = x
  r : ∀ t ∈ Icc 0 D.B.T, threshold b < ‖D.y x t‖
  centreBounded : ∀ t ∈ Icc 0 D.B.T, ‖centre (D.trace x t)‖ ≤ centreBound D.B M
  energyBounded : ∀ t ∈ Icc 0 D.B.T,
    |Pair.en 1 (D.y x) (D.u x) t| + ‖D.y x t‖^2 ≤ 2*Pair.energyC D.B.L0*b^2
  orbit : Pair.Orbit D.B.T 1 D.B.L0 (D.y x) (D.u x) 0 (D.F x)
  dc : ∀ t ∈ Icc 0 D.B.T, HasDerivWithinAt (D.c x) (D.a x t) (Icc 0 D.B.T) t
  da : ∀ t ∈ Icc 0 D.B.T, HasDerivWithinAt (D.a x) (D.J x t) (Icc 0 D.B.T) t
  dx : ∀ t ∈ Icc 0 D.B.T, ∀ i : Fin 2,
    HasDerivWithinAt (fun v => (D.trace x v i).1) (D.trace x t i).2 (Icc 0 D.B.T) t
  dv : ∀ t ∈ Icc 0 D.B.T, ∀ i : Fin 2,
    HasDerivWithinAt (fun v => (D.trace x v i).2)
      ((n:ℝ)⁻¹ • gravity (diff (D.trace x t) i (partner i)) + D.B.E t (D.trace x t i).1)
      (Icc 0 D.B.T) t

namespace Setup
variable (D : Setup) {x : Two}

theorem uncut {t : ℝ} (h : D.R ≤ ‖D.y x t‖) (hs : D.S = Pair.scale n) (i : Fin 2) :
    force D.B D.S D.R t (positions (D.trace x t)) i =
    (n:ℝ)⁻¹ • gravity (diff (D.trace x t) i (partner i)) + D.B.E t (D.trace x t i).1 := by
  have hh : D.R ≤ ‖D.S⁻¹ • diff (D.trace x t) i (partner i)‖ := by
    fin_cases i
    · exact h
    · change D.R ≤ ‖D.S⁻¹ • ((D.trace x t 1).1 - (D.trace x t 0).1)‖
      rw [← neg_sub,smul_neg,norm_neg]; exact h
  change mutualForce D.S D.R (diff (D.trace x t) i (partner i)) + _ = _
  rw [mutualForce_exact D.hs D.hr hh,hs,Pair.scale_cube]
  rfl

theorem survives (hs : D.S = Pair.scale n) (hb : 2 ≤ b) (hR : D.R = threshold b)
    (hi : D.input b M x) (hc : x ∉ D.risk b M) : Survives D n b M x := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 D.B.T) : D.R < ‖D.y x t‖ :=
    lt_of_not_ge fun h => hc (D.risk_of_hit hb hR hi ⟨t,ht,h⟩)
  have ho := D.orbit x ⟨D.B.hT.le,le_rfl⟩ (fun t ht => (hd t ht).le)
  refine ⟨D.initial x,fun t h => hR.ge.trans_lt (hd t h),fun _ => D.centre_bound hi.1,
    ?_,ho,fun _ => D.dc x,fun _ => D.da x,fun _ => D.dx x,?_⟩
  · intro t ht
    have e := (Pair.monitor_le.mp
      (ho.monitor_bound D.B.hT_le_one (by linarith : 1 ≤ b) hi.2.2 ht)).2
    unfold Pair.en
    linarith [e.1,e.2]
  · intro t ht i
    exact (D.dv x ht i).congr_deriv (D.uncut (hd t ht).le hs i)

end Setup
end Binary

namespace VP.Picard.Initial
variable (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
def comparison (hn : 0 < n) (hb : 0 < b) : Setup :=
  ⟨I.ref ht hT,Pair.scale n,threshold b,Pair.scale_pos hn,threshold_pos hb⟩

def binaryGood (hn : 0 < n) (hb : 0 < b) :=
  I.valid n ∩ (I.comparison ht hT hn hb).clear n b I.supportBound

/-- Explicit, finite-n statement of l:binaryvolume. -/
theorem lemma_binaryvolume (hn : 0 < n) (hb : 2 ≤ b) (hs : Pair.scale n * b < 1) :
    let bp : 0 < b := by linarith
    let D := I.comparison ht hT hn bp
    let G := I.binaryGood ht hT hn bp
    MeasurableSet G ∧ SymmetricEvent G ∧
    (I.iid n).real Gᶜ ≤ I.binaryCost (I.ref ht hT) / b^18 ∧
    ∀ z ∈ G, ∀ i j, i ≠ j → binary b z i j →
      Survives D n b I.supportBound (select i j z) := by
  intro bp D G
  refine ⟨(I.valid_meas n).inter (D.clear_meas n bp _),(I.valid_symm n).inter (D.clear_symm n _ _),
    I.binary_probability hn D rfl hb rfl,?_⟩
  intro z hz i j hij h
  have he : (z i).1 ≠ (z j).1 := norm_sub_pos_iff.mp (hz.1.1 i j hij)
  exact D.survives rfl hb rfl (D.input_of_sample hn rfl hs h he
    (I.supportBound_le (hz.1.2 i).ne') (I.supportBound_le (hz.1.2 j).ne')) (hz.2 i j hij)

end VP.Picard.Initial
end
end NewtonI

import NewtonI.Probe.Window

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600

namespace Path
variable {B : NewtonBackground} {N : ℕ} {R C D : ℝ}
variable {P Q : Path B R} {Ω : Type*} [MeasurableSpace Ω] {S : NewtonSample B N Ω}
    {ω : Ω} {J G H : Set ℝ} {e : ℝ}

theorem transfer (c : 0 ≤ C) (d : 0 ≤ D)
    (a : J ⊆ P.dom) (b : G ⊆ Q.dom)
    (h : Comparison (P.trace S ω) (Q.trace S ω) J G H e)
    (len : volume.real J ≤ probeH N) (cl : ∀ t ∈ H, ‖P.X t-Q.X t‖ ≤ R)
    (p : P.single S ω D) (q : Q.single S ω D)
    (g : Q.grid S ω C G) : P.result S ω (bound B C D) J := by
  have ht := P.compare_field Q a b h.trim h.log h.n h.small h.fine len cl
  have hl := h.log
  have hh := probeH_pos h.n
  have hr := P.pos
  have hL : 0 ≤ probeLog N := zero_le_one.trans hl
  have hcap := capacity B c d
  have hc : C ≤ bound B C D := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr h.hits)
    exact g.1.trans (by gcongr)
  · apply (h.absolute 2 (by decide)).trans
    have h₂ : (N:ℝ)⁻¹*(∑ j, (Q.trace S ω j).H G 2) ≤ C * probeH N := g.2.1
    linarith only [h₂,mul_le_mul_of_nonneg_right hcap hh.le]
  · apply (h.absolute 3 (by decide)).trans
    have h₃ : (N:ℝ)⁻¹*(∑ j, (Q.trace S ω j).H G 3) ≤ C*probeLog N*probeH N := g.2.2.1
    linarith only [h₃,mul_le_mul_of_nonneg_right hcap (mul_nonneg hL hh.le),
      mul_le_mul_of_nonneg_right hl hh.le]
  · have he := h.difference c d g.1 g.2.2.1 (fun j => (p j).1) (fun j => (q j).1)
    let U := (N:ℝ)⁻¹ • (∑ j, (P.trace S ω j).F J)
    let V := (N:ℝ)⁻¹ • (∑ j, (Q.trace S ω j).F G)
    have hb : ‖V-Q.integral G‖ ≤ C*R*probeLog N*probeH N := g.2.2.2
    rw [norm_sub_rev] at ht
    apply (norm_sub_le_norm_sub_add_norm_sub U V _).trans
    apply (add_le_add he ((norm_sub_le_norm_sub_add_norm_sub V (Q.integral G) _).trans
      (add_le_add hb ht))).trans
    unfold bound
    linarith only [show 0 ≤ (8*C+1)*R*probeLog N*probeH N by positivity]

end Path

end
end NewtonI.Probe

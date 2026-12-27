import NewtonI.Probe.Transfer

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600


variable {N : ℕ} {R e C D : ℝ} {J G H : Set ℝ}
abbrev count (X : Fin N → Trace R) (J : Set ℝ) (c : ℝ) :=
  Finset.univ.filter (fun j => (X j).hit J c)

structure Comparison (X Y : Fin N → Trace R) (J G H : Set ℝ) (e : ℝ) : Prop where
  n : 1 < N
  pos : 0 < R
  small : R ≤ 1
  log : 1 ≤ probeLog N
  step : 0 ≤ e
  fine : e ≤ R^3*probeH N
  trim : Trimming J G H e
  left : ∀ j, J ⊆ (X j).dom
  right : ∀ j, G ⊆ (Y j).dom
  close : ∀ j, ∀ t ∈ H, (X j).Compared (Y j) t t
  clipped : ∀ j, ∀ t ∈ J, ∃ u ∈ G, (X j).Compared (Y j) t u

namespace Comparison
variable {X Y : Fin N → Trace R} (h : Comparison X Y J G H e)
include h

theorem hits : (count X J 10).card ≤ (count Y G 20).card := by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨_,t,ht,hr⟩ := Finset.mem_filter.mp hj
  obtain ⟨u,hu,hh⟩ := h.clipped j t ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,hh.hit hr⟩

lemma sample_pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.n; omega)
lemma paid (ν : ℕ) (hn : ν ≤ 3) :
    (R^ν)⁻¹*e ≤ probeH N := by
  have hp := h.pos
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h.fine.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le h.small hn) (probeH_pos h.n).le)

theorem absolute (ν : ℕ) (hn : ν ≤ 3) :
    (N:ℝ)⁻¹*(∑ j, (X j).A J ν) ≤
      8*((N:ℝ)⁻¹*(∑ j, (Y j).H G ν))+probeH N := by
  have hb : ∀ j, (X j).A J ν ≤ 8*(Y j).H G ν + probeH N :=
    fun j => (Trace.absolute (h.left j) (h.right j) h.trim (h.close j) hn).trans
      (add_le_add le_rfl (h.paid ν hn))
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hb j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hs
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans
  rw [mul_add,inv_mul_cancel_left₀ h.sample_pos.ne']
  exact le_of_eq (by ring)

theorem difference (c : 0 ≤ C) (d : 0 ≤ D)
    (hc : ((count Y G 20).card : ℝ) ≤ C*N*R^2*probeH N)
    (h₃ : (N:ℝ)⁻¹*(∑ j, (Y j).H G 3) ≤ C*probeLog N*probeH N)
    (hx : ∀ j, (X j).H (X j).dom 2 ≤ D*probeLog N/R)
    (hy : ∀ j, (Y j).H (Y j).dom 2 ≤ D*probeLog N/R) :
    ‖(N:ℝ)⁻¹ • (∑ j, (X j).F J) - (N:ℝ)⁻¹ • (∑ j, (Y j).F G)‖ ≤
      (32*C+2+2*D*C)*R*probeLog N*probeH N := by
  have hr := h.pos
  have hn := h.sample_pos
  have hl := h.log
  have hh := probeH_pos h.n
  have hp : 0 < probeLog N := by linarith
  have Hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    Trace.signed (h.left j) (h.right j) h.trim (h.close j) h.step (hx j) (hy j))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at Hs
  rw [← smul_sub,← Finset.sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans Hs)
    (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans
  have hcost := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*(D*probeLog N/R) by positivity)
  have h₂ : 2*(R^2)⁻¹*e ≤ 2*R*probeLog N*probeH N := by
    apply (mul_le_mul_of_nonneg_left h.fine (by positivity : 0 ≤ 2*(R^2)⁻¹)).trans
    field_simp
    linarith
  apply le_trans _ (show 32*R*(C*probeLog N*probeH N)+2*R*probeLog N*probeH N+
      (N:ℝ)⁻¹*(C*N*R^2*probeH N*(2*(D*probeLog N/R))) ≤ _ from le_of_eq (by field_simp))
  apply le_trans _ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₃
      (show 0 ≤ 32*R by positivity)) h₂)
    (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ (N:ℝ)⁻¹)))
  unfold count
  rw [mul_add,mul_add,inv_mul_cancel_left₀ hn.ne']
  exact le_of_eq (by ring)
end Comparison

end
end NewtonI.Probe

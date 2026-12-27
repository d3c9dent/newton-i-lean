import NewtonI.Cover.Profiles

/-! Transfer to a single representative of each occupied cell. The
reference allowance includes the grid rounding error. -/
open Set Function
open scoped RealInnerProductSpace Classical
open CoulombR3.Section1
namespace NewtonI
open Tube Binary Pair
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 8192
namespace Tube.Model
variable (A : Model) {U : History} {e s t : ℝ}

lemma slack : 2*A.δ 4 < A.δ 3 := by
  rw [← A.δ_step 3]
  have h₁ : 2 < A.b^A.p₁ := by
    apply A.large.trans_lt
    exact lt_self_pow₀ (by linarith [A.large]) (by have := A.hundred; omega)
  exact mul_lt_mul_of_pos_right h₁ (A.δ_pos _)

theorem common (h : Solves A.D U s t e) (h₀ : U.gap A.ref s+e/A.S ≤ 2*A.δ 5) :
    ∀ u ∈ uIcc s t, U.gap A.ref u ≤ A.b^A.p₁*(U.gap A.ref s+e/A.S) ∧
      U.gap A.ref u ≤ A.δ 3 := by
  have hr := A.ref_solves h.start h.finish
  have h₁ : U.gap A.ref s ≤ A.δ 3 := by
    linarith only [div_nonneg h.nn A.sp.le,h₀,A.δ_lt 4,A.slack]
  have h₂ : A.b^A.p₁*(U.gap A.ref s+e/A.S) < A.δ 3 := by
    apply lt_of_le_of_lt _ A.slack
    rw [← A.δ_step 4,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left h₀ (pow_nonneg A.bp.le _)
  have hh (u) (hu : u ∈ uIcc s t) (hz : ∀ v ∈ uIcc s u, U.gap A.ref v ≤ A.δ 3) :
      U.gap A.ref u ≤ A.b^A.p₁*(U.gap A.ref s+e/A.S) := by
    simpa only [add_zero] using A.joint (h.restrict hu) (hr.restrict hu)
      (A.neighborhood hz) (A.ref_close s u)
  intro u hu
  have h₃ := prevent_exit (h.gap hr) h₁ h₂ hh u hu
  exact ⟨h₃,h₃.trans h₂.le⟩
end Tube.Model

namespace Cover.Family
variable (A : Family) {i : Key} {x y : Two} {U : History} {e t : ℝ}

def occupied : Finset Key := A.keys.filter (fun i => (A.cell i).Nonempty)
lemma occupied_count : (A.occupied.card : ℝ) ≤ prefactor A.M*A.b^(60*A.p+6) :=
  le_trans (by exact_mod_cast Finset.card_filter_le _ _) A.key_count
lemma occupied_mem (h : x ∈ A.valid) : A.key x ∈ A.occupied :=
  Finset.mem_filter.mpr ⟨A.key_mem h,⟨x,h,rfl⟩⟩
lemma covers : (⋃ i ∈ A.occupied, A.cell i) = A.valid := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨_,_,h⟩ => h.1, fun h => ⟨_,A.occupied_mem h,h,rfl⟩⟩

def representative (i : Key) : Two :=
  if hi : i ∈ A.occupied then (Finset.mem_filter.mp hi).2.choose else 0

lemma rep_mem (hi : i ∈ A.occupied) : A.representative i ∈ A.cell i := by
  simp only [representative,hi,dite_true]
  exact (Finset.mem_filter.mp hi).2.choose_spec

lemma rep_meas : Measurable (fun x => A.representative (A.key x)) :=
  (measurable_of_countable A.representative).comp A.key_meas

lemma common (hx : x ∈ A.cell i) (hy : y ∈ A.cell i)
    (h : Solves A.D U 0 t e) (h₀ : U.gap (A.arc x) 0 ≤ A.δ)
    (hp : e/A.S ≤ A.δ/4) :
    ∀ u ∈ uIcc 0 t, U.gap (A.arc y) u ≤ A.b^A.p*(U.gap (A.arc y) 0+e/A.S) ∧
      U.gap (A.arc y) u ≤ thickness A.b A.p 3 := by
  have hg := A.initial_gap hx.1 hy.1 (Eq.trans hx.2 (Eq.symm hy.2))
  have hh : U.gap (A.arc y) 0 + e/A.S ≤ 2*A.δ := by
    linarith only [U.gap_triangle (A.arc x) (A.arc y) 0,hg,h₀,hp,A.δ_pos]
  exact (A.model y hy.1).common h hh

lemma common_pair {V : History} {f d : ℝ} (hi : i ∈ A.occupied)
    (hx : x ∈ A.cell i) (hy : y ∈ A.cell i)
    (h : Solves A.D U 0 t e) (h' : Solves A.D V 0 t f)
    (h₀ : U.gap (A.arc x) 0 ≤ A.δ) (h₁ : V.gap (A.arc y) 0 ≤ A.δ)
    (hp : e/A.S ≤ A.δ/4) (hp' : f/A.S ≤ A.δ/4)
    (hd : ∀ u ∈ uIcc 0 t, ‖U.c u - V.c u‖ ≤ d) :
    ∀ u ∈ uIcc 0 t, A.S*U.relGap V u ≤ A.b^A.p*(A.S*U.relGap V 0+max e f+A.S*d) :=
  (A.model _ (A.rep_mem hi).1).difference h h'
    (fun _ hu => (A.common hx (A.rep_mem hi) h h₀ hp _ hu).2)
    (fun _ hu => (A.common hy (A.rep_mem hi) h' h₁ hp' _ hu).2) hd

end Cover.Family
end
end NewtonI

import CoulombR3.Section1.Weights

/-!
# Restricting a test group to a prefix

The net argument for Proposition `p:test` first restricts a probe on `[0,s]` to the nearest
time-grid prefix `[0,s']`.  This file records that operation on `TestGroup`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1
namespace TestGroup

variable {k : ℕ} (TG : TestGroup k)

/-- Restrict a test group to the prefix `[0,a] ⊆ [0,TG.t₁]`. -/
noncomputable def restrictPrefix (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ TG.t₁) : TestGroup k where
  toGroupSystem := TG.toGroupSystem.restrict 0 a ha0 TG.zero_mem_J
    ⟨by rw [TG.ht₀]; exact ha0, ha⟩
  ht₀ := rfl
  s_le_one := ha.trans TG.s_le_one
  hN3 := TG.hN3
  G := TG.G
  hG := TG.hG
  C₀ := TG.C₀
  hC₀ := TG.hC₀
  Emax := TG.Emax
  hEmax := TG.hEmax
  hB_zero := TG.hB_zero
  hF_bound := fun i t ht => TG.hF_bound i t
    ⟨by rw [TG.ht₀]; exact ht.1, ht.2.trans ha⟩
  hg_bound := fun i t ht => TG.hg_bound i t
    ⟨by rw [TG.ht₀]; exact ht.1, ht.2.trans ha⟩
  hinit_xv := TG.hinit_xv
  hinit_sep := TG.hinit_sep

@[simp] lemma restrictPrefix_t₀ (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ TG.t₁) :
    (TG.restrictPrefix a ha0 ha).t₀ = 0 := rfl

@[simp] lemma restrictPrefix_t₁ (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ TG.t₁) :
    (TG.restrictPrefix a ha0 ha).t₁ = a := rfl

@[simp] lemma restrictPrefix_x (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ TG.t₁) :
    (TG.restrictPrefix a ha0 ha).x = TG.x := rfl

@[simp] lemma restrictPrefix_v (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ TG.t₁) :
    (TG.restrictPrefix a ha0 ha).v = TG.v := rfl

@[simp] lemma restrictPrefix_g (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ TG.t₁) :
    (TG.restrictPrefix a ha0 ha).g = TG.g := rfl

@[simp] lemma restrictPrefix_cls (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ TG.t₁) :
    (TG.restrictPrefix a ha0 ha).cls = TG.cls := rfl

end TestGroup
end Section1
end CoulombR3

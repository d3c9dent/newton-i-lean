import CoulombR3.Section1.Probe

/-!
# Relabeling the interaction classes of a test group

A `GroupSystem k` carries a class function `cls : Fin k → ℕ`.  Its dynamics and its
interaction partner filters depend on `cls` only through the *equality pattern* of the
labels.  This file proves that replacing `cls` by any other function with the same equality
pattern gives a group system (and a test group) with the same dynamics.

The main constructions are:

* `GroupSystem.relabel`, `TestGroup.relabel`: relabel the classes while keeping every
  dynamical field unchanged;
* `canonicalCls`, `canonicalClsFun`: a canonical `Fin k`-valued representative of the
  equality pattern of an arbitrary `Fin k → ℕ` class function;
* `GroupSystem.canonicalize`, `TestGroup.canonicalize`: the corresponding canonical
  representative of a group system / test group;
* `IsNetGroup.relabel`: `IsNetGroup` is invariant under relabeling (it depends on the
  class partition, not on the numerical names of the classes);
* `IsProbeMember.relabel`: the same for the probe-member predicate.

The canonical class function takes values in the finite family `Fin k → Fin k`, which is
what allows the class-by-class net theorem of `Net.lean` to be combined into a uniform net
over all probes.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-! ### Canonical representatives of a class partition -/

/-- The canonical representative of the class of `i` for a class function `cls`: the
smallest label `j : Fin k` with the same class as `i`. -/
def canonicalCls {k : ℕ} (cls : Fin k → ℕ) (i : Fin k) : Fin k :=
  (Finset.univ.filter (fun j : Fin k => cls j = cls i)).min'
    (by
      have hmem : i ∈ Finset.univ.filter (fun j : Fin k => cls j = cls i) := by simp
      exact ⟨i, hmem⟩)

lemma canonicalCls_mem {k : ℕ} (cls : Fin k → ℕ) (i : Fin k) :
    canonicalCls cls i ∈ Finset.univ.filter (fun j : Fin k => cls j = cls i) :=
  Finset.min'_mem _ _

/-- The canonical representative lies in the class it represents. -/
lemma cls_canonicalCls {k : ℕ} (cls : Fin k → ℕ) (i : Fin k) :
    cls (canonicalCls cls i) = cls i := by
  have hmem := canonicalCls_mem cls i
  exact (Finset.mem_filter.mp hmem).2

/-- The canonical representative has exactly the same equality pattern as the original
class function. -/
lemma canonicalCls_eq_iff {k : ℕ} (cls : Fin k → ℕ) (i j : Fin k) :
    canonicalCls cls i = canonicalCls cls j ↔ cls i = cls j := by
  constructor
  · intro h
    calc cls i = cls (canonicalCls cls i) := (cls_canonicalCls cls i).symm
      _ = cls (canonicalCls cls j) := by rw [h]
      _ = cls j := cls_canonicalCls cls j
  · intro h
    refine le_antisymm ?_ ?_
    · refine Finset.min'_le _ _ ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [cls_canonicalCls cls j, h]
    · refine Finset.min'_le _ _ ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [cls_canonicalCls cls i, ← h]

/-- The canonical class function, packaged as an element of the finite family
`Fin k → Fin k`. -/
def canonicalClsFun {k : ℕ} (cls : Fin k → ℕ) : Fin k → Fin k :=
  fun i => canonicalCls cls i

@[simp] lemma canonicalClsFun_apply {k : ℕ} (cls : Fin k → ℕ) (i : Fin k) :
    canonicalClsFun cls i = canonicalCls cls i := rfl

/-- The canonical class function has the same equality pattern as `cls`. -/
lemma canonicalClsFun_eq_iff {k : ℕ} (cls : Fin k → ℕ) (i j : Fin k) :
    canonicalClsFun cls i = canonicalClsFun cls j ↔ cls i = cls j :=
  canonicalCls_eq_iff cls i j

/-- The canonical class function takes values below `k`, hence lies in the finite family
`Fin k → Fin k`. -/
lemma canonicalClsFun_val_lt {k : ℕ} (cls : Fin k → ℕ) (i : Fin k) :
    (canonicalClsFun cls i).val < k :=
  (canonicalCls cls i).isLt

/-- Equality pattern after coercion to `ℕ`. -/
lemma canonicalClsFun_coe_eq_iff {k : ℕ} (cls : Fin k → ℕ) (i j : Fin k) :
    ((canonicalClsFun cls i : ℕ) = (canonicalClsFun cls j : ℕ)) ↔ cls i = cls j := by
  constructor
  · intro h
    exact (canonicalCls_eq_iff cls i j).mp (Fin.ext h)
  · intro h
    exact congrArg Fin.val ((canonicalCls_eq_iff cls i j).mpr h)

/-! ### Relabeling a group system -/

namespace GroupSystem

variable {k : ℕ}

/-- Relabel the interaction classes of a group system by a function `cls'` with the same
equality pattern.  All dynamical data are kept unchanged. -/
def relabel (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    GroupSystem k where
  t₀ := S.t₀
  t₁ := S.t₁
  ht := S.ht
  N := S.N
  hN := S.hN
  L₀ := S.L₀
  hL₀ := S.hL₀
  cls := cls'
  x := S.x
  v := S.v
  u := S.u
  g := S.g
  F := S.F
  B := S.B
  hx_cont := S.hx_cont
  hv_cont := S.hv_cont
  hx_int := S.hx_int
  hv_eq := S.hv_eq
  hsep := by
    intro i j hij hne t ht
    exact S.hsep i j ((hcls i j).mp hij) hne t ht
  hF_int := S.hF_int
  hB_int := S.hB_int
  hF_lip := S.hF_lip
  hu_int := by
    intro i a ha b hb
    rw [S.hu_int i a ha b hb]
    refine intervalIntegral.integral_congr ?_
    intro t _
    have hfilter :
        (Finset.univ.filter (fun j : Fin k => cls' i = cls' j ∧ i ≠ j)) =
        (Finset.univ.filter (fun j : Fin k => S.cls i = S.cls j ∧ i ≠ j)) := by
      refine Finset.filter_congr ?_
      intro j _
      rw [hcls i j]
    rw [hfilter]

@[simp] lemma relabel_t₀ (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).t₀ = S.t₀ := rfl

@[simp] lemma relabel_t₁ (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).t₁ = S.t₁ := rfl

@[simp] lemma relabel_ht (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).ht = S.ht := rfl

@[simp] lemma relabel_N (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).N = S.N := rfl

@[simp] lemma relabel_hN (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).hN = S.hN := rfl

@[simp] lemma relabel_L₀ (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).L₀ = S.L₀ := rfl

@[simp] lemma relabel_hL₀ (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).hL₀ = S.hL₀ := rfl

@[simp] lemma relabel_cls (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).cls = cls' := rfl

@[simp] lemma relabel_cls_apply (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) (i : Fin k) :
    (S.relabel cls' hcls).cls i = cls' i := rfl

@[simp] lemma relabel_x (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).x = S.x := rfl

@[simp] lemma relabel_x_apply (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) (i : Fin k) (t : ℝ) :
    (S.relabel cls' hcls).x i t = S.x i t := rfl

@[simp] lemma relabel_v (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).v = S.v := rfl

@[simp] lemma relabel_v_apply (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) (i : Fin k) (t : ℝ) :
    (S.relabel cls' hcls).v i t = S.v i t := rfl

@[simp] lemma relabel_u (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).u = S.u := rfl

@[simp] lemma relabel_u_apply (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) (i : Fin k) (t : ℝ) :
    (S.relabel cls' hcls).u i t = S.u i t := rfl

@[simp] lemma relabel_g (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).g = S.g := rfl

@[simp] lemma relabel_g_apply (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) (i : Fin k) (t : ℝ) :
    (S.relabel cls' hcls).g i t = S.g i t := rfl

@[simp] lemma relabel_F (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).F = S.F := rfl

@[simp] lemma relabel_F_apply (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) (i : Fin k) (t : ℝ) :
    (S.relabel cls' hcls).F i t = S.F i t := rfl

@[simp] lemma relabel_B (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).B = S.B := rfl

@[simp] lemma relabel_B_apply (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) (i : Fin k) (t : ℝ) :
    (S.relabel cls' hcls).B i t = S.B i t := rfl

@[simp] lemma relabel_J (S : GroupSystem k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ S.cls i = S.cls j) :
    (S.relabel cls' hcls).J = S.J := rfl

/-- The canonical representative of a group system: relabel by the canonical class
function.  It is a group system with the same dynamics and with classes valued in `Fin k`. -/
def canonicalize (S : GroupSystem k) : GroupSystem k :=
  S.relabel (fun i => (canonicalClsFun S.cls i : ℕ))
    (fun i j => canonicalClsFun_coe_eq_iff S.cls i j)

@[simp] lemma canonicalize_cls (S : GroupSystem k) :
    S.canonicalize.cls = fun i => (canonicalClsFun S.cls i : ℕ) := rfl

@[simp] lemma canonicalize_cls_apply (S : GroupSystem k) (i : Fin k) :
    S.canonicalize.cls i = (canonicalClsFun S.cls i : ℕ) := rfl

lemma canonicalize_cls_val_lt (S : GroupSystem k) (i : Fin k) :
    S.canonicalize.cls i < k :=
  (canonicalClsFun S.cls i).isLt

@[simp] lemma canonicalize_x (S : GroupSystem k) : S.canonicalize.x = S.x := rfl

@[simp] lemma canonicalize_v (S : GroupSystem k) : S.canonicalize.v = S.v := rfl

@[simp] lemma canonicalize_u (S : GroupSystem k) : S.canonicalize.u = S.u := rfl

@[simp] lemma canonicalize_g (S : GroupSystem k) : S.canonicalize.g = S.g := rfl

@[simp] lemma canonicalize_F (S : GroupSystem k) : S.canonicalize.F = S.F := rfl

@[simp] lemma canonicalize_B (S : GroupSystem k) : S.canonicalize.B = S.B := rfl

@[simp] lemma canonicalize_N (S : GroupSystem k) : S.canonicalize.N = S.N := rfl

@[simp] lemma canonicalize_L₀ (S : GroupSystem k) : S.canonicalize.L₀ = S.L₀ := rfl

@[simp] lemma canonicalize_t₀ (S : GroupSystem k) : S.canonicalize.t₀ = S.t₀ := rfl

@[simp] lemma canonicalize_t₁ (S : GroupSystem k) : S.canonicalize.t₁ = S.t₁ := rfl

@[simp] lemma canonicalize_J (S : GroupSystem k) : S.canonicalize.J = S.J := rfl

end GroupSystem

/-! ### Relabeling a test group -/

namespace TestGroup

variable {k : ℕ}

/-- Relabel the interaction classes of a test group by a function `cls'` with the same
equality pattern, keeping all inherited and additional test-group data unchanged. -/
def relabel (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    TestGroup k where
  toGroupSystem := TG.toGroupSystem.relabel cls' hcls
  ht₀ := TG.ht₀
  s_le_one := TG.s_le_one
  hN3 := TG.hN3
  G := TG.G
  hG := TG.hG
  C₀ := TG.C₀
  hC₀ := TG.hC₀
  Emax := TG.Emax
  hEmax := TG.hEmax
  hB_zero := TG.hB_zero
  hF_bound := TG.hF_bound
  hg_bound := TG.hg_bound
  hinit_xv := TG.hinit_xv
  hinit_sep := by
    intro i j hij hne
    exact TG.hinit_sep i j ((hcls i j).mp hij) hne

@[simp] lemma relabel_toGroupSystem (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).toGroupSystem = TG.toGroupSystem.relabel cls' hcls := rfl

@[simp] lemma relabel_t₀ (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).t₀ = TG.t₀ := rfl

@[simp] lemma relabel_t₁ (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).t₁ = TG.t₁ := rfl

@[simp] lemma relabel_ht (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).ht = TG.ht := rfl

@[simp] lemma relabel_N (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).N = TG.N := rfl

@[simp] lemma relabel_hN (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).hN = TG.hN := rfl

@[simp] lemma relabel_L₀ (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).L₀ = TG.L₀ := rfl

@[simp] lemma relabel_hL₀ (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).hL₀ = TG.hL₀ := rfl

@[simp] lemma relabel_cls (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).cls = cls' := rfl

@[simp] lemma relabel_cls_apply (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) (i : Fin k) :
    (TG.relabel cls' hcls).cls i = cls' i := rfl

@[simp] lemma relabel_x (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).x = TG.x := rfl

@[simp] lemma relabel_x_apply (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) (i : Fin k) (t : ℝ) :
    (TG.relabel cls' hcls).x i t = TG.x i t := rfl

@[simp] lemma relabel_v (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).v = TG.v := rfl

@[simp] lemma relabel_v_apply (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) (i : Fin k) (t : ℝ) :
    (TG.relabel cls' hcls).v i t = TG.v i t := rfl

@[simp] lemma relabel_u (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).u = TG.u := rfl

@[simp] lemma relabel_u_apply (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) (i : Fin k) (t : ℝ) :
    (TG.relabel cls' hcls).u i t = TG.u i t := rfl

@[simp] lemma relabel_g (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).g = TG.g := rfl

@[simp] lemma relabel_g_apply (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) (i : Fin k) (t : ℝ) :
    (TG.relabel cls' hcls).g i t = TG.g i t := rfl

@[simp] lemma relabel_F (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).F = TG.F := rfl

@[simp] lemma relabel_F_apply (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) (i : Fin k) (t : ℝ) :
    (TG.relabel cls' hcls).F i t = TG.F i t := rfl

@[simp] lemma relabel_B (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).B = TG.B := rfl

@[simp] lemma relabel_B_apply (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) (i : Fin k) (t : ℝ) :
    (TG.relabel cls' hcls).B i t = TG.B i t := rfl

@[simp] lemma relabel_J (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).J = TG.J := rfl

@[simp] lemma relabel_G (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).G = TG.G := rfl

@[simp] lemma relabel_C₀ (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).C₀ = TG.C₀ := rfl

@[simp] lemma relabel_Emax (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).Emax = TG.Emax := rfl

@[simp] lemma relabel_s_le_one (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).s_le_one = TG.s_le_one := rfl

@[simp] lemma relabel_ht₀ (TG : TestGroup k) (cls' : Fin k → ℕ)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    (TG.relabel cls' hcls).ht₀ = TG.ht₀ := rfl

/-- The canonical representative of a test group: relabel by the canonical class function.
It has the same dynamics and its class function takes values in `Fin k`. -/
def canonicalize (TG : TestGroup k) : TestGroup k :=
  TG.relabel (fun i => (canonicalClsFun TG.cls i : ℕ))
    (fun i j => canonicalClsFun_coe_eq_iff TG.cls i j)

@[simp] lemma canonicalize_cls (TG : TestGroup k) :
    TG.canonicalize.cls = fun i => (canonicalClsFun TG.cls i : ℕ) := rfl

@[simp] lemma canonicalize_cls_apply (TG : TestGroup k) (i : Fin k) :
    TG.canonicalize.cls i = (canonicalClsFun TG.cls i : ℕ) := rfl

lemma canonicalize_cls_val_lt (TG : TestGroup k) (i : Fin k) :
    TG.canonicalize.cls i < k :=
  (canonicalClsFun TG.cls i).isLt

@[simp] lemma canonicalize_x (TG : TestGroup k) : TG.canonicalize.x = TG.x := rfl

@[simp] lemma canonicalize_v (TG : TestGroup k) : TG.canonicalize.v = TG.v := rfl

@[simp] lemma canonicalize_u (TG : TestGroup k) : TG.canonicalize.u = TG.u := rfl

@[simp] lemma canonicalize_g (TG : TestGroup k) : TG.canonicalize.g = TG.g := rfl

@[simp] lemma canonicalize_F (TG : TestGroup k) : TG.canonicalize.F = TG.F := rfl

@[simp] lemma canonicalize_B (TG : TestGroup k) : TG.canonicalize.B = TG.B := rfl

@[simp] lemma canonicalize_N (TG : TestGroup k) : TG.canonicalize.N = TG.N := rfl

@[simp] lemma canonicalize_L₀ (TG : TestGroup k) : TG.canonicalize.L₀ = TG.L₀ := rfl

@[simp] lemma canonicalize_G (TG : TestGroup k) : TG.canonicalize.G = TG.G := rfl

@[simp] lemma canonicalize_C₀ (TG : TestGroup k) : TG.canonicalize.C₀ = TG.C₀ := rfl

@[simp] lemma canonicalize_Emax (TG : TestGroup k) : TG.canonicalize.Emax = TG.Emax := rfl

@[simp] lemma canonicalize_t₀ (TG : TestGroup k) : TG.canonicalize.t₀ = TG.t₀ := rfl

@[simp] lemma canonicalize_t₁ (TG : TestGroup k) : TG.canonicalize.t₁ = TG.t₁ := rfl

@[simp] lemma canonicalize_J (TG : TestGroup k) : TG.canonicalize.J = TG.J := rfl

end TestGroup

/-! ### Transport of the net and probe predicates along relabeling -/

/-- `IsNetGroup` depends only on the dynamics and the class partition, not on the numerical
names of the classes. -/
lemma IsNetGroup.relabel {k : ℕ} {E : ℝ → R3 → R3} {L₀ C₀ Emax b N s : ℝ}
    {cls cls' : Fin k → ℕ} {TG : TestGroup k}
    (hnet : IsNetGroup E L₀ C₀ Emax b N s cls TG)
    (hcls : ∀ i j, cls' i = cls' j ↔ TG.cls i = TG.cls j) :
    IsNetGroup E L₀ C₀ Emax b N s cls' (TG.relabel cls' hcls) := by
  rcases hnet with ⟨hN, ht₁, hL₀, hC₀, hEmax, hG, hclsTG, hF, hg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hN
  · simpa using ht₁
  · simpa using hL₀
  · simpa using hC₀
  · simpa using hEmax
  · simpa using hG
  · rfl
  · intro i t
    simpa using hF i t
  · intro i t ht
    simpa using hg i t ht

/-- `IsProbeMember` is invariant under relabeling the classes. -/
lemma IsProbeMember.relabel {B : VlasovBackground} {N k_star : ℕ} {R s : ℝ} {k : ℕ}
    {TG : TestGroup k} {i : Fin k} {cls' : Fin k → ℕ}
    (h : IsProbeMember B N k_star R s TG i)
    (hcls : ∀ j l, cls' j = cls' l ↔ TG.cls j = TG.cls l) :
    IsProbeMember B N k_star R s (TG.relabel cls' hcls) i :=
  ⟨h.1, h.2.relabel hcls⟩

/-! ### Canonicalization of an arbitrary probe -/

/-- Every probe member can be replaced by one whose class function takes values in the
finite family `Fin k → Fin k`, with the same dynamics and the same class partition. -/
lemma TestGroup.canonicalize_isProbeMember {B : VlasovBackground} {N k_star : ℕ} {R s : ℝ}
    {k : ℕ} {TG : TestGroup k} {i : Fin k}
    (h : IsProbeMember B N k_star R s TG i) :
    IsProbeMember B N k_star R s TG.canonicalize i := by
  have h' := h.relabel (cls' := fun j => (canonicalClsFun TG.cls j : ℕ))
    (fun j l => canonicalClsFun_coe_eq_iff TG.cls j l)
  simpa [TestGroup.canonicalize] using h'

end Section1
end CoulombR3

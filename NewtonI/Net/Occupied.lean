import NewtonI.Net.Binary

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

namespace Point
open Binary Tube
variable {A : Cover.Family} {n p : ℕ} {β u t b L E H M C : ℝ} {x y : Point A}

def Paired (β u : ℝ) (x : Point A) := Window β u x.R ∧ ¬ x.R.clean x.i
def realizes (β u : ℝ) (x : Point A) (c : Fin 2 × Word) :=
  ∃ z ∈ A.valid, word A z = c.2 ∧
    ∀ t ∈ Icc 0 u, ‖x.path t-A.D.trace z t c.1‖ ≤ tolerance A.n β

lemma paired_realizes (a : Ready A β) (h : Paired β u x) :
    ∃ c ∈ records A, realizes β u x c := by
  obtain ⟨⟨s,_,_,h₁,hu⟩,hn⟩ := h
  unfold Trial.clean at hn
  push Not at hn
  obtain ⟨e,hi,hb⟩ := hn
  have he : ∃ l : Fin 2, ∀ v, x.path v = x.R.P.two e.l e.r v l := by
    rcases hi with h|h
    · exact ⟨0,fun _ => by rw [path,h]; rfl⟩
    · exact ⟨1,fun _ => by rw [path,h]; rfl⟩
  obtain ⟨l,hl⟩ := he
  have hv := x.R.P.valid x.R.init hb
  refine ⟨(l,_),Finset.mem_product.mpr ⟨Finset.mem_univ _,word_mem a hv⟩,
    _,hv,rfl,?_⟩
  intro t ht
  rw [hl]
  exact ((x.R.tracked s hb).1 t (Icc_subset_Icc_right hu.2 ht)).2.2 l |>.trans
    (tracked_budget a x.R h₁)

theorem paired_cover (a : Ready A β) (hβ : 0 < β) (hb : β ≤ 1/10) (hu : u ∈ A.I) :
    Covered (Paired (A:=A) β u) ((A.n:ℝ)^97) (near u (4*tolerance A.n β)) := by
  apply Covered.realize (records A) (records_count a) (realizes β u) (fun _ => paired_realizes a)
  rintro x y c _ _ ⟨z,hz,hc,h⟩ ⟨w,hw,hc',h'⟩ t ht
  have hh := trace_close a hβ hb hz hw (hc.trans hc'.symm) (Icc_subset_Icc_right hu.2 ht) c.1
  have he := norm_sub_le_norm_sub_add_norm_sub (x.path t) (A.D.trace z t c.1) (y.path t)
  have he' := norm_sub_le_norm_sub_add_norm_sub (A.D.trace z t c.1) (A.D.trace w t c.1) (y.path t)
  rw [norm_sub_rev (A.D.trace w t c.1)] at he'
  linarith only [he,he',hh,h t ht,h' t ht]

theorem clean_cover (h : Uniform (bulkK0 β) L M E C) (a : Ready A β)
    (hL : A.D.B.L0 = L) (hM : A.M = M) (hE : A.D.B.Emax = E)
    (hu : u ∈ A.I) (hβ : 0 < β) :
    Covered (Clean (A:=A) β u)
      ((A.n:ℝ)^(exponent (bulkK0 β) C + 2)) (near u (C*tolerance A.n β)) := by
  let K := bulkK0 β
  refine Covered.indexed (Finset.range (K+1)) (slice β u)
    (fun k => k*(A.n:ℝ)^exponent K C) ?_ ?_ ?_
  · intro x
    refine ⟨fun hx => ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (x.R.block_size hx.1.2.2.1 hβ x.i)),hx,rfl⟩,fun ⟨_,_,hx⟩ => hx.1⟩
  · exact fun k hk => slice_cover h (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      A hL hM hE a.sample hu hβ
  · let W := (A.n:ℝ)^exponent K C
    have h₁ : 0 ≤ W := Real.rpow_nonneg a.pos.le _
    have hh : (K:ℝ)+1 ≤ A.n := a.block
    calc
      _ ≤ ∑ _ ∈ Finset.range (K+1), (A.n:ℝ)*W := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ h₁
        exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans (by linarith)
      _ = ((K:ℝ)+1)*(A.n*W) := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; rfl
      _ ≤ (A.n:ℝ)*(A.n*W) := mul_le_mul_of_nonneg_right hh (mul_nonneg a.pos.le h₁)
      _ = _ := by
        rw [Real.rpow_add a.pos,Real.rpow_two]
        unfold W K
        ring

end Point

end
end NewtonI.Net

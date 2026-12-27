import NewtonI.Estimate.Layer
import NewtonI.Outside.RankMargin

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside.Scheme
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {A : Scheme V} {H D : Support V}
variable {ret cut : Bool} {n m l R i : ℕ} {s N c α ε σ : ℝ}
variable {f g : Support V → ℝ} {W : ℕ → ℝ} {k : Kernel V} {S : Finset (Support V)}
local notation "rk" => CoulombR3.Section3.exteriorRank

variable {M B C : ℝ} {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ}

structure Weights (A : Scheme V) (R : ℕ) (N M c B C α ε : ℝ)
    (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ) : Prop where
  limits : A.Limits R
  valid : A.Valid
  scale : Append.Scale A.r.K R A.r.n A.r.δ N c B C α ε
  tilt : 0 < α
  prices : Append.Prices M (N^(1-ε)) w wl
  control : Append.rankBudget A.r.K R A.r.δ N M c B A.r.F w wl
  chosen : A.deep = false → Append.Witness A.r.K R A.r.δ N M c B α ε A.r.H A.r.F w wl
  pairs : A.deep = true → Append.Pairs A.r.H A.r.F M (N^(1-ε)) w

lemma bound_mono {x y : ℝ} (hn : 1 < N) (h : x ≤ y) :
    Append.bound n N c x ≤ Append.bound n N c y :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn.le h) (Real.exp_pos _).le

namespace Weights
variable (h : Weights A R N M c B C α ε w wl) (hm : 0 < m)
variable (L : Layer A ret R n cut l S)
include h L

lemma cost_relative (hr : ret = true) (hd : A.deep = false) (hs : H ∈ S) :
    Append.selectedRate A.r.K A.r.δ α ε (rk A.r.F A.r.H) (Append.extra A.r.F A.r.H H) ≤
      exponent ret cut l α ε - ε - ε := by
  have he := h.scale.eps
  have ha := h.tilt
  have t := L.test H hs
  have hrel : A.relative ret = true := by simp [relative, hr, hd]
  rw [cutoff, ite_eq_left hrel, haltRank, ite_eq_left hrel] at t
  rw [Append.selectedRate, exponent, ite_eq_left hr]
  have anti : StrictAnti (rankThreshold A.r.K A.r.δ) :=
    rankThreshold_strictAnti h.limits.hk h.limits.hd h.limits.hu
  have hbase := h.limits.base
  by_cases hc : cut = true
  · have hstop : rankThreshold A.r.K A.r.δ
        (A.gmin + Append.extra A.r.F A.r.H H) ≤ -60 := t.mpr hc
    have hle : A.gmin + Append.extra A.r.F A.r.H H ≤
        rk A.r.F A.r.H + Append.extra A.r.F A.r.H H :=
      Nat.add_le_add_right hbase _
    have hcut : rankThreshold A.r.K A.r.δ
        (rk A.r.F A.r.H + Append.extra A.r.F A.r.H H) ≤ -60 :=
      (anti.antitone hle).trans hstop
    rw [ite_eq_left hcut, ite_eq_left hc]
    linarith
  · rw [ite_eq_right hc]
    by_cases hcut : rankThreshold A.r.K A.r.δ
        (rk A.r.F A.r.H + Append.extra A.r.F A.r.H H) ≤ -60
    · rw [ite_eq_left hcut]
      have hu := h.scale.unit
      split <;> linarith
    · rw [ite_eq_right hcut]
      split
      next hl =>
        have u : 1 ≤ Append.extra A.r.F A.r.H H := by
          unfold Append.extra
          have := L.plus hr hs hl
          omega
        have le : (1 : ℝ) ≤ Append.extra A.r.F A.r.H H := by exact_mod_cast u
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Append.extra A.r.F A.r.H H)]

include hm

lemma selected (hr : ret = true) (hd : A.deep = false) :
    ∑ H ∈ S, supportF hm H (capFactor M w H) wl C ≤
      Append.bound n N c (exponent ret cut l α ε) := by
  have hw : ∀ e, 0 ≤ w e := by
    intro e
    rw [← h.prices.sum]
    exact Finset.sum_nonneg (fun _ _ => h.prices.nn _ _)
  apply le_trans (Append.relative h.scale (h.chosen hd) hm h.prices.threshold hw h.prices.nn
    (Finset.mem_Icc.mp L.count).2 S (z:=exponent ret cut l α ε-ε-ε) ?_)
  · exact bound_mono h.scale.growth (by linarith)
  intro H hs
  obtain ⟨a,b⟩ := L.crossing hr hs
  have hi := (Finset.mem_filter.mp (L.take H hs)).2.2.2.2.1
  rw [L.indices h.valid hs hr hd] at hi
  exact ⟨L.connected hs,L.nonempty hs,L.short h.valid hs,hi,a,b,h.cost_relative L hr hd hs⟩

lemma prescribed (hr : ret = true) (hd : A.deep = true) (hc : cut ≠ true) :
    ∑ H ∈ S, supportF hm H (capFactor M w H) wl C ≤
      Append.bound n N c (exponent ret cut l α ε) := by
  apply le_trans (Append.appended h.scale h.control hm (h.pairs hd) h.prices
    (Finset.mem_Icc.mp L.count).2 S (high:=l=0) ?_)
  · apply bound_mono h.scale.growth
    rw [Append.drop,exponent,ite_eq_right hc,ite_eq_left hr]
    split <;> linarith
  intro H hs
  obtain ⟨a,b⟩ := L.crossing hr hs
  have le := h.limits.slack H (mt (L.test H hs).mp hc)
    (fun hf => (by simp [relative, hd] at hf))
  rw [Layer.absolute_rank (by simp [relative,hd] : A.relative ret = false)] at le
  exact ⟨L.connected hs,L.nonempty hs,L.short h.valid hs,by omega,a,b,L.plus hr hs⟩

lemma plain (hb : A.relative ret = false) (ht : ret = true → cut = true) :
    ∑ H ∈ S, supportF hm H (capFactor M w H) wl C ≤
      Append.bound n N c (exponent ret cut l α ε) := by
  apply le_trans (Append.absolute h.scale h.control hm h.prices.nn
    (Finset.mem_Icc.mp L.count).2 S (z:=exponent ret cut l α ε-ε-ε) ?_)
  · exact bound_mono h.scale.growth (by linarith)
  intro H hs
  refine ⟨L.connected hs,L.short h.valid hs,A.take_rank h.valid (L.take _ hs),?_⟩
  have he := h.scale.eps
  unfold exponent
  by_cases hc : cut = true
  · rw [ite_eq_left hc]
    linarith [L.small hs hb hc h.limits]
  rw [ite_eq_right hc,ite_eq_right (mt ht hc)]
  linarith [h.scale.rank (rk A.r.F H)]

omit L in
theorem summed : Summed A R N c α ε (fun H => supportF hm H (capFactor M w H) wl C) := by
  intro ret n cut l S L
  by_cases hr : ret = true
  · cases hd : A.deep with
    | false => exact h.selected hm L hr hd
    | true =>
      by_cases hc : cut = true
      · exact h.plain hm L (by simp [relative,hd]) (fun _ => hc)
      exact h.prescribed hm L hr hd hc
  exact h.plain hm L (by simp [relative,hr]) (fun u => (hr u).elim)

end Weights

end
end NewtonI.Outside.Scheme

import NewtonI.Coordinates.Matching
import NewtonI.Coordinates.Loads

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open PinMoment Timing
variable {bg : Background} {i : ℕ} {u v : V} {s : ℝ}

lemma touching_adj (P : Trial A) {j k : PairId A.n} (h : k ∈ touching j) :
    ¬ k.IsDiag ∧ (P.label j).Adj (P.label k) := by
  obtain ⟨a,b,c,r,q,rfl,rfl,t⟩ := (Finset.mem_filter.mp h).2
  refine ⟨by simpa using q,?_⟩
  rw [show P.label s(a,b) = Edge.make r from edge_pair P.thre r,
    show P.label s(b,c) = Edge.make q from edge_pair P.thre q]
  exact Edge.adj_iff.mpr ⟨fun e => t (by rw [← key_make r,← key_make q,e]),b,
    Edge.second r,Edge.first q⟩

lemma neighbor_charge (T : Twin P Q) (j : PairId A.n) {W : Set ℝ} (w : W ⊆ P.commonSet Q) :
    (∫ t in W, neighbors T j t) ≤ ∑ l ∈ P.G.neighbors (P.label j), ∫ t in W, P.kernel Q l l t := by
  have inj : InjOn P.label (touching j) := by
    intro l hl m hm e
    have q := congrArg key e
    rwa [show key (P.label l) = l from edge_spec P.thre (touching_adj P hl).1,
      show key (P.label m) = m from edge_spec P.thre (touching_adj P hm).1] at q
  rw [neighbors_integral _ _ w]
  have sub : (touching j).image P.label ⊆ P.G.neighbors (P.label j) := by
    intro l h
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
    exact Edge.mem.mpr (touching_adj P hm).2
  have m := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun l => ∫ t in W, P.kernel Q l l t) sub
    (fun l _ _ => integral_nonneg (fun t => P.kernel_nonneg Q l l t))
  rw [Finset.sum_image inj] at m
  exact m

lemma load_price_ge (bg : Background) (hb : 1 ≤ A.b) :
    A.b ^ (3*centrePow bg+4) ≤ loadPrice bg A.b := by
  unfold loadPrice loadExponent jointExponent
  exact pow_le_pow_right₀ hb (by omega)

lemma angular_near (T : Twin P Q) (ne : u ≠ v)
    (hm : Prefix.profilePower A = bg.p) (hb : 3456002 ≤ A.b)
    (p : P.Stopped) (q : Q.Stopped)
    (hp : P.passing (P.label s(u.val,v.val))) (hq : Q.passing (P.label s(u.val,v.val)))
    (hc : |s-P.G.τ (P.label s(u.val,v.val))| ≤ A.b^centrePow bg * P.G.h (P.label s(u.val,v.val)))
    (hd : |s-Q.G.τ (P.label s(u.val,v.val))| ≤ A.b^centrePow bg * Q.G.h (P.label s(u.val,v.val)))
    (b : P.MatchedBounds Q bg i (P.label s(u.val,v.val)) s) :
    Near T (pinParam bg i) u v s (loadPrice bg A.b) (P.N^(-pinLevels bg i)) ∧
    (∫ t in window (pinParam bg i) A.n (P.commonTime Q) s, neighbors T s(u.val,v.val) t) ≤
      8 * P.N^(-10 * (pinParam bg i).chi) := by
  refine ⟨⟨ne,b.1.trans (load_price_ge (A:=A) bg (by linarith)), b.2.1,
    loads_of_passages hm hb p q hp hq hc hd⟩,?_⟩
  exact (neighbor_charge T _ (W:=P.pinWindow Q (pinLevels bg i) s) inter_subset_left).trans b.2.2
end
end NewtonI.Coordinates

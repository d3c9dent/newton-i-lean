import NewtonI.Coordinates.Response
import NewtonI.Coordinates.Tariff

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

section
open Sync PinMoment Reduction.Blocks
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : CoulombR3.Section2.Particles.State A.n} {v : Seg (P.commonTime Q)}

variable {β : ℝ}


def wt (T : Twin P Q) (i j : V) (s t : ℝ) := |t-s| * T.K s(i.val,j.val) t

lemma wt_nn (T : Twin P Q) (i j : V) (s : ℝ) (ht : t ∈ P.commonSet Q) :
    0 ≤ wt T i j s t := mul_nonneg (abs_nonneg _) (K_nonneg T _ ht)

lemma wt_int (T : Twin P Q) (i j : V) (s : ℝ) :
    IntegrableOn (wt T i j s) (P.commonSet Q) :=
  (ContinuousOn.mul (by fun_prop) (K_cont T _)).integrableOn_Icc
variable (hr : |r| ≤ 1) (link : Pinned L T p S U i j s r δ ρ Y)
    (y : L.Bound T.ha (lastStage T S U r) Y) (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ)
    (near : Near T p i j s C β)
include hr link y c d b near

lemma match_point (hu : L.off (P.commonTime Q) u) (l : V) (hx : ‖x‖ ≤ 1) (ht : t ∈ P.commonSet Q) :
    ‖curve T.ha (T.block i j) t (CoulombR3.Section2.Particles.diff (L.column T.ha (lastStage T S U r) u l x t) i j)‖ ≤
      C * hit i j l s t u * wt T i j s t +
        env C δ ρ (P.commonSet Q) (window p A.n (P.commonTime Q) s) (wt T i j s) t * Y := by
  have h := T.dominates i j (fun e => near.ne (Subtype.ext e))
  rw [at_curve T.ha _ ht]
  refine env_point ht c d b y.1 (hit_nn i j l s t u) (wt_nn T i j s ht) ?_ ?_
  · intro w
    exact ((T.block i j ⟨t,ht⟩).le_of_opNorm_le (h.2 _) _).trans
      ((mul_le_mul_of_nonneg_left (freeresp link near hr y d b hu l hx w)
        (h.nonneg ht)).trans_eq (by unfold wt; ring))
  exact ((T.block i j ⟨t,ht⟩).le_of_opNorm_le (h.2 _) _).trans
    ((mul_le_mul_of_nonneg_left (link.moment y u hu l x hx t ht)
      (h.nonneg ht)).trans_eq (by change T.K _ t * (2*Y*|t-s|) = _; unfold wt; ring))
end

section
open Sync PinMoment Reduction.Blocks
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : CoulombR3.Section2.Particles.State A.n} {v : Seg (P.commonTime Q)}

variable {β : ℝ}


def share (C : ℝ) (e : Sym2 V) (l : V) := if l ∈ e then C else 0
def ticket (C : ℝ) (e : Sym2 V) (l : V) := 2 * (share C e l * C)
def flat (C : ℝ) := 2 * (C*C)

lemma share_nn (c : 0 ≤ C) (e : Sym2 V) (l : V) : 0 ≤ share C e l := by
  unfold share; split <;> simp [rate_nn c]

lemma share_hit (c : 0 ≤ C) (i j l : V) (s t u : ℝ) :
    C * hit i j l s t u ≤ share C s(i,j) l := by
  have h := rate_nn c
  unfold share hit
  simp only [Sym2.mem_iff]
  split_ifs <;> simp_all

variable (hr : |r| ≤ 1) (link : Pinned L T p S U i j s r δ ρ Y)
    (y : L.Bound T.ha (lastStage T S U r) Y) (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ)
    (near : Near T p i j s C β)
include hr link y c d b near

theorem match_bill :
    L.CostAt T.ha (lastStage T S U r) (T.term s(i,j)) (ticket C s(i,j))
      (2*tariff C δ ρ β) Y := by
  have ik := wt_int T i j s
  obtain ⟨ie,we⟩ := env_int measurableSet_Icc (window_meas p A.n (P.commonTime Q) s)
    ik near.total near.tail c d b
  rw [T.term_mk]
  refine pairAt i j _ y ie we (c:=fun l t => share C s(i,j) l * wt T i j s t)
    (B:=fun l => share C s(i,j) l * C) (fun l => ik.const_mul _) ?_ ?_ ?_
  · intro l
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left near.total (share_nn c _ _)
  · intro u hu l x hx t ht
    exact (match_point hr link y c d b near hu l hx ht).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (share_hit c i j l s t u)
        (wt_nn T i j s ht)) _)
  intro t ht j' x hx
  simpa only [hit_diag,mul_zero,zero_mul,zero_add] using
    match_point hr link y c d b near ht j' hx (Ioo_subset_Icc_self ht.1)
end

section
open Sync PinMoment Reduction.Blocks
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : CoulombR3.Section2.Particles.State A.n} {v : Seg (P.commonTime Q)}

variable {β : ℝ}


variable {M : Finset (Sym2 V)}
def Exclusive (M : Finset (Sym2 V)) : Prop :=
  ∀ l : V, ∀ e ∈ M, l ∈ e → ∀ f ∈ M, l ∈ f → e = f

lemma tickets (c : 0 ≤ C) (h : Exclusive M) (l : V) :
    (∑ e ∈ M, ticket C e) l ≤ flat C := by
  rw [Finset.sum_apply]
  by_cases w : ∃ e ∈ M, l ∈ e
  · obtain ⟨e,m,g⟩ := w
    rw [Finset.sum_eq_single_of_mem e m]
    · simp [ticket,share,g,flat]
    intro f mf ne
    have no : l ∉ f := fun hf => ne (h l f mf hf e m g)
    simp [ticket,share,no]
  push Not at w
  rw [Finset.sum_eq_zero fun e he => by simp [ticket,share,w e he]]
  have t := rate_nn c
  unfold flat; positivity

theorem matching_bill (hr : |r| ≤ 1) (y : L.Bound T.ha (lastStage T S U r) Y)
    (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ) (h : Exclusive M)
    (near : ∀ i j : V, s(i,j) ∈ M → ∃ s, Pinned L T p S U i j s r δ ρ Y ∧ Near T p i j s C β) :
    L.Cost T.ha (lastStage T S U r) (T.pile M) (flat C) (M.card * (2*tariff C δ ρ β)) Y := by
  have w : ∀ e ∈ M, L.CostAt T.ha (lastStage T S U r) (T.term e) (ticket C e)
      (2*tariff C δ ρ β) Y := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨s,li,nr⟩ := near i j he
      exact match_bill hr li y c d b nr
  simpa only [Finset.sum_const,nsmul_eq_mul,Twin.pile] using
    (Layout.CostAt.sum M T.term (ticket C) (fun _ => 2*tariff C δ ρ β) w).toCost (tickets c h)
end
end
end NewtonI.Coordinates

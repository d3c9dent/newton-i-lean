import CoulombR3.Section3.CoordinatesMatchPoint
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open Sync PinMoment Reduction.Blocks
variable {P Q : GroupSystem n} {T : Twin P Q} {V : Set (Fin n)}
    {L : Layout V} {D : Path (duration P Q) (Op (State n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State n} {v : Seg (duration P Q)}

variable {β : ℝ}


def share (C : ℝ) (e : Sym2 V) (l : V) := if l ∈ e then gain (2*C) else 0
def ticket (C : ℝ) (e : Sym2 V) (l : V) := 2 * (share C e l * C)
def flat (C : ℝ) := 2 * (gain (2*C)*C)

lemma share_nn (c : 0 ≤ C) (e : Sym2 V) (l : V) : 0 ≤ share C e l := by
  unfold share; split <;> simp [gain_nn c]

lemma share_hit (c : 0 ≤ C) (i j l : V) (s t u : ℝ) :
    gain (2*C) * hit i j l s t u ≤ share C s(i,j) l := by
  have h := gain_nn c
  unfold share hit
  simp only [Sym2.mem_iff]
  split_ifs <;> simp_all

variable (a1 : duration P Q ≤ 1) (hr : |r| ≤ 1) (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U)
    (link : L.Link i j s) (fit : L.Fits (duration P Q))
    (reg : (L.matrix T.ha (lastStage T S U r)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S U r) Y)
    (cb : L.Cost T.ha (lastStage T S U r) (T.feedback V) 0 ρ Y)
    (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ) (near : Near T p i j s C δ β)
include a1 hr no yes link fit reg y cb c d b near

theorem match_bill :
    L.CostAt T.ha (lastStage T S U r) (T.term s(i,j)) (ticket C s(i,j))
      (2*tariff C δ ρ β) Y := by
  have ik := wt_int T i j s
  obtain ⟨ie,we⟩ := env_int measurableSet_Icc (window_meas p n (duration P Q) s)
    ik near.total near.tail c d b
  rw [T.term_mk]
  refine pairAt i j _ y ie we (c:=fun l t => share C s(i,j) l * wt T i j s t)
    (B:=fun l => share C s(i,j) l * C) (fun l => ik.const_mul _) ?_ ?_ ?_
  · intro l
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left near.total (share_nn c _ _)
  · intro u hu l x hx t ht
    exact (match_point a1 hr no yes link fit reg y cb c d b near hu l hx ht).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (share_hit c i j l s t u)
        (wt_nn T i j s ht)) _)
  intro t ht j' x hx
  simpa only [hit_diag,mul_zero,zero_mul,zero_add] using
    match_point a1 hr no yes link fit reg y cb c d b near ht j' hx (Ioo_subset_Icc_self ht.1)

end
end CoulombR3.Section3.Coordinates

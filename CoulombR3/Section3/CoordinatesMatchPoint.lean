import CoulombR3.Section3.CoordinatesFreeResp
import CoulombR3.Section3.CoordinatesTariff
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


def wt (T : Twin P Q) (i j : V) (s t : ℝ) := |t-s| * T.K s(i.val,j.val) t

lemma wt_nn (T : Twin P Q) (i j : V) (s : ℝ) (ht : t ∈ common P Q) :
    0 ≤ wt T i j s t := mul_nonneg (abs_nonneg _) (K_nonneg T _ ht)

lemma wt_int (T : Twin P Q) (i j : V) (s : ℝ) :
    IntegrableOn (wt T i j s) (common P Q) :=
  (ContinuousOn.mul (by fun_prop) (K_cont T _)).integrableOn_Icc
variable (a1 : duration P Q ≤ 1) (hr : |r| ≤ 1) (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U)
    (link : L.Link i j s) (fit : L.Fits (duration P Q))
    (reg : (L.matrix T.ha (lastStage T S U r)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S U r) Y)
    (cb : L.Cost T.ha (lastStage T S U r) (T.feedback V) 0 ρ Y)
    (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ) (near : Near T p i j s C δ β)
include a1 hr no yes link fit reg y cb c d b near

lemma match_point (hu : L.off (duration P Q) u) (l : V) (hx : ‖x‖ ≤ 1) (ht : t ∈ common P Q) :
    ‖curve T.ha (T.block i j) t (diff (L.column T.ha (lastStage T S U r) u l x t) i j)‖ ≤
      gain (2*C) * hit i j l s t u * wt T i j s t +
        env C δ ρ (common P Q) (window p n (duration P Q) s) (wt T i j s) t * Y := by
  have h := T.dominates i j (fun e => near.ne (Subtype.ext e))
  rw [at_curve T.ha _ ht]
  refine env_point ht c d b y.1 (hit_nn i j l s t u) (wt_nn T i j s ht) ?_ ?_
  · intro w
    exact ((T.block i j ⟨t,ht⟩).le_of_opNorm_le (h.2 _) _).trans
      ((mul_le_mul_of_nonneg_left (freeresp a1 hr no yes link fit reg y cb c d b near hu l hx w)
        (h.nonneg ht)).trans_eq (by unfold wt; ring))
  exact ((T.block i j ⟨t,ht⟩).le_of_opNorm_le (h.2 _) _).trans
    ((mul_le_mul_of_nonneg_left (link.moment fit reg (last_dynamic T S U r) y u hu l x hx t ht)
      (h.nonneg ht)).trans_eq (by change T.K _ t * (2*Y*|t-s|) = _; unfold wt; ring))

end
end CoulombR3.Section3.Coordinates

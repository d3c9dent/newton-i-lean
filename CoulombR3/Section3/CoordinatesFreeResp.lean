import CoulombR3.Section3.CoordinatesApplyArc
import CoulombR3.Section3.CoordinatesCostAt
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

variable (a1 : duration P Q ≤ 1) (hr : |r| ≤ 1) (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U)
    (link : L.Link i j s) (fit : L.Fits (duration P Q))
    (reg : (L.matrix T.ha (lastStage T S U r)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S U r) Y)
    (cb : L.Cost T.ha (lastStage T S U r) (T.feedback V) 0 ρ Y)
    (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ) (near : Near T p i j s C δ β)
include a1 hr no yes link fit reg y cb c d b near
theorem freeresp (hu : L.off (duration P Q) u) (l : V) (hx : ‖x‖ ≤ 1)
    (ht : t ∈ window p n (duration P Q) s) :
    ‖sep i j (L.column T.ha (lastStage T S U r) u l x t)‖ ≤
      gain (2*C) * (hit i j l s t u + (10*δ+2*ρ)*Y) * |t-s| := by
  exact concentrated a1 hr c near (link.valid fit) ht.1 (Z:=L.column T.ha (lastStage T S U r) u l x)
    (L.green_int_time T.ha _ u (fire l x)) (link.anchor_eq fit reg u l x)
    (fun _ a _ h => relative_position (T:=T) (last_dynamic T S U r) hu i j l x a h)
    (by have y0 := y.1; have e := hit_nn i j l s t u; positivity) (impulse_remainder hr no yes link fit reg y cb near hu l hx ht)
end
end CoulombR3.Section3.Coordinates

import CoulombR3.Section3.CoordinatesMaps
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 300000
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

lemma concentrated {Z : ℝ → State n} {β R : ℝ} (a1 : duration P Q ≤ 1) (hr : |r| ≤ 1)
    (c : 0 ≤ C) (near : Near T p i j s C δ β) (hs : s ∈ common P Q)
    (ht : t ∈ common P Q) (iz : IntegrableOn Z (common P Q))
    (eq : Z s i = Z s j)
    (move : ∀ u ∈ common P Q, ∀ v ∈ common P Q, sep i j (Z v) - sep i j (Z u) =
      ∫ r in u..v, relative i j (Z r))
    (pr : 0 ≤ R)
    (rest : ∀ v, v = s ∨ between s t v →
      ‖relative i j (Z v) - ∫ w in s..v, coupled T i j r w (Z w)‖ ≤ R) :
    ‖sep i j (Z t)‖ ≤ gain (2*C) * R * |t-s| := by
  

  refine arc_maps (E:=State n) (a:=duration P Q) (C:=C) (s:=s) (t:=t) (R:=R)
    (X:=sep i j) (W:=relative i j) (A:=coupled T i j r) (Z:=Z) (k:=T.K s(i.val,j.val))
    a1 c hs ht iz ?_ ?_ ?_ ?_ ?_ pr ?_ ?_ ?_
  · change sep i j (Z s) = 0 ∧ relative i j (Z s) = 0
    exact zeros (n:=n) i.val j.val (Z s) eq
  · exact coupled_cont T i j r
  · exact K_cont T s(i.val,j.val)
  · exact fun _ h => K_nonneg T s(i.val,j.val) h
  · exact move
  · exact fun v h => coupled_bound T near.ne hr h (Z v)
  · exact rest
  exact near.total
end
end CoulombR3.Section3.Coordinates

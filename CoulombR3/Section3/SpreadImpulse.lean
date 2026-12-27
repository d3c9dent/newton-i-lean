import CoulombR3.Section3.SpreadBooked
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {e : LocalEdge P} {Y₁ Y₂ : Set ℝ}
    (tab : Pins.Timetable P B U r.base A d bM)

lemma negligible {x y c a : ℝ} (s : x < y) (l : 0 < a) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^x ≤ a*(n:ℝ)^y := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr s)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (c/a)),
    eventually_ge_atTop 1] with n h p
  have u : 0 < (n:ℝ) := by exact_mod_cast p
  have e := mul_le_mul_of_nonneg_right ((div_le_iff₀' l).mp h)
    (Real.rpow_pos_of_pos u x).le
  simpa only [comp_apply,mul_assoc,←Real.rpow_add u,sub_add_cancel] using e

lemma minor (U : Pins.Calibration) :
    ∀ᶠ n : ℕ in atTop, 2*Restoration.R (1/20) n +
        Restoration.R (2*(1/1000)+3/10/2) n ≤ U.ε*(n:ℝ)^(-(1/3:ℝ)) := by
  filter_upwards [negligible (c:=2) (by norm_num : -(1/2:ℝ)+1/20 < -(1/3:ℝ)) (half_pos U.he),
    negligible (c:=1) (by norm_num : -(1/2:ℝ)+(2*(1/1000)+3/10/2) < -(1/3:ℝ))
      (half_pos U.he)] with n h k
  unfold Restoration.R
  linarith

def Pressure (U : Pins.Calibration) (P : GroupSystem n) (B : ExtendedBackground) (A : ℝ) :=
  ∀ e : LocalEdge P, ¬e.IsolatedAtSpeed B.toVlasovBackground U.ε →
    ∃ f : LocalEdge P, e.Adj f ∧ P.N^(3/10:ℝ) < Pins.weight B A f

end
end CoulombR3.Section3.Spread

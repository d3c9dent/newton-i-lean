import CoulombR3.Section3.SpreadQuartile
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

include tab in
theorem windows (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (cy : loopSet ⊤ S₀) :
    Nonempty (Windows B A hn hc S₀) := by
  let q := qtime B A (labels hn hc)
  have m (e) : Monotone (q e) := (tab.law (labels hn hc e)).mono P.t₁
  obtain ⟨e,u,f,v,ne,l⟩ := lemma_2_10_span q m S₀ cy
  rcases l with l|l
  · refine ⟨⟨e,f,u,v,ne,_,_,qualify (tab.law _) (1/10) (1/5) (by norm_num) (by norm_num)
      (by norm_num),qualify (tab.law _) (1/2) (3/5) (by norm_num) (by norm_num)
      (by norm_num),Icc_subset_Icc ((m f) (by norm_num : (1/4:ℝ) ≤ 1/2))
        ((m f) (by norm_num : (3/5:ℝ) ≤ 3/4)),?_⟩⟩
    exact fun t mt s ms => (l _ mt _ ms).trans (le_abs_self _)
  refine ⟨⟨e,f,u,v,ne,_,_,qualify (tab.law _) (4/5) (9/10) (by norm_num) (by norm_num)
    (by norm_num),qualify (tab.law _) (2/5) (1/2) (by norm_num) (by norm_num)
    (by norm_num),Icc_subset_Icc ((m f) (by norm_num : (1/4:ℝ) ≤ 2/5))
      ((m f) (by norm_num : (1/2:ℝ) ≤ 3/4)),?_⟩⟩
  intro t mt s ms
  rw [abs_sub_comm]
  exact (l _ mt _ ms).trans (le_abs_self _)

namespace Windows
variable (w : Windows B A hn hc S₀)

def target (j : Sym2 (Fin n)) :=
  if j = w.outer then w.first else if j = w.inner then w.second
  else Pins.mid B A (labels hn hc j)

def book (a : Route r H) : Pins.Request n :=
  ⟨a.i,Reduction.edges (a.J.map H.hom),w.target,a.q.order.paths⟩

lemma outer_eq : w.target w.outer = w.first := ite_eq_left rfl
lemma inner_eq : w.target w.inner = w.second := by simp [target,w.diff.symm]
end Windows

end
end CoulombR3.Section3.Spread

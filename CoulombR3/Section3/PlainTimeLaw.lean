import CoulombR3.Section3.PlainProjected
import CoulombR3.Section3.VolumeExtraPrice
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

def clocks (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  Pins.lawOf B A ∘ labels hn hc

lemma clocks_finite (u : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (j : Sym2 (Fin n)) : IsFiniteMeasure (clocks B A hn hc j) := by
  have h := physical u.phys.first
  have p : 3 ≤ P.N := by rw [h.size]; exact_mod_cast hn
  exact ⟨lt_top_iff_ne_top.mpr ((labels hn hc j).omega_finite h.zero B.hT p)⟩

lemma orient_time (u : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (a : τ (history P 0) = P.t₁) (o : Orientation q) :
    clocks B A hn hc ∘ label q = omega B A τ o (history P 0) := by
  funext e
  let l := labels hn hc (label q e)
  have eq : label q e = s((o.child e).val,(o.father e).val) := by
    unfold label; rw [o.names]; rfl
  have ne : ¬ (label q e).IsDiag := by rw [eq,Sym2.mk_isDiag_iff]; exact o.ne e
  have t : P.t₁ ≤ B.T := (prefix_info u.phys.first).2.2.2
  rw [physical_omega (physical u.phys.first) (t.trans B.hT_le_one) B A a o e]
  change P.pulseWeightMeasure l.left l.right B.T B.Tbar A = _
  have e' : s(l.left,l.right) = s((o.child e).val,(o.father e).val) :=
    (labels_spec hn hc _ ne).trans eq
  rcases Sym2.eq_iff.mp e' with ⟨h,g⟩|⟨h,g⟩
  · rw [h,g]
  rw [h,g,mass_swap]

theorem physical_projection (u : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (s : Result r B A k i hn hc m₀ q) (a : τ (history P 0) = P.t₁)
    (o : Orientation q) :
    (Pins.timeProduct (clocks B A hn hc) H).map (project q) =
      (∏ e ∈ omitted q, ENNReal.ofReal (weights B A hn hc e)) •
      Measure.pi (omega B A τ o (history P 0)) := by
  have fin := clocks_finite u
  rw [project_times s.sub.2,orient_time u a o]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  exact (ENNReal.ofReal_toReal (measure_ne_top (clocks B A hn hc e) univ)).symm
end
end CoulombR3.Section3.FirstEquality

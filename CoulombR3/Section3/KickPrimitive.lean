import CoulombR3.Section3.KickAccurate
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

namespace Kick
variable {e : LocalEdge P} {F : PulseProfile P e.left e.right} {s a N : ℝ} {l : LocalTestParams}

variable {i₀ j₀ : Fin n} {p : RoughPin}

def tol (N : ℝ) := N ^ (-(1/8:ℝ))
def cost (w : Coordinates.Range) (N : ℝ) := (2+2*bulkK0 w.β)*tol N

lemma tol_nn (N : ℝ) (p : 0 ≤ N) : 0 ≤ tol N := Real.rpow_nonneg p _
lemma cost_nn (w : Coordinates.Range) (n : ℕ) : 0 ≤ cost w n := by
  unfold cost tol; positivity
lemma exact_tol (n : ℕ) : Restoration.R (3/8) n = tol n := by
  unfold Restoration.R tol; norm_num

lemma single_force (h : Physical P) (i j : Fin n) : Restoration.single P i j = bulkPairForce P i j := by
  funext t; unfold Restoration.single bulkPairForce edgeX; rw [h.size]

lemma Accurate.unpaid (x : w.Prefixes B A P) (m : Accurate w B A P)
    (hs : s ∈ Icc 0 P.t₁) (i : Fin n) :
    ‖unpaid B P i s - ∑ j ∈ strong w B A P i, ∫ r in (0:ℝ)..s, Restoration.single P i j r‖ ≤ tol n := by
  rw [from_zero x (show i ∉ strong w B A P i from fun y => (adj_strong.mp y).1 rfl) hs,
    ←exact_tol]
  exact m.rem i _ hs

lemma Accurate.light (x : w.Prefixes B A P) (m : Accurate w B A P)
    (hs : s ∈ Icc 0 P.t₁) (ne : i₀ ≠ j₀) (h : ¬hard B A P i₀ j₀) :
    ‖∫ r in (0:ℝ)..s, Restoration.single P i₀ j₀ r‖ ≤ tol n := by
  have ph := physical x.first
  obtain ⟨_,_,_,_,_,sys,_⟩ := x.first
  have v := norm_integral_bulkPairForce_sum_le sys i₀ {j₀} (by simpa using ne)
    hs.1 (hs.2.trans_eq sys.2.2.2.1)
  simp only [Finset.sum_singleton] at v
  rw [single_force ph,←exact_tol]
  exact v.trans (m.trace _ _ ne (by rw [←ph.size]; exact not_lt.mp h) _ hs)

lemma Prediction.pay (h : Prediction B P C i₀ j₀ p) (x : w.Prefixes B A P)
    (hs : s ∈ Icc 0 P.t₁) :
    ‖(∫ r in (0:ℝ)..s, Restoration.single P i₀ j₀ r) -
      (∫ r in (0:ℝ)..s, force n B.T p r)‖ ≤ tol n := by
  have ph := physical x.first
  have y := (one_cont ph i₀ j₀).integrableOn_compact (μ:=volume) isCompact_Icc
  have a := y.mono_set (Ioc_subset_Icc_self (a:=(0:ℝ)) (b:=P.t₁))
  have b := a.mono_set (Ioc_subset_Ioc_right hs.2)
  have f := force_int P.N B.T p
  rw [←ph.size, intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.1,
    ←integral_sub b f.integrableOn]
  apply (norm_integral_le_integral_norm _).trans
  refine (setIntegral_mono_set (a.sub f.integrableOn).norm
    (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))).trans ?_
  rw [single_force ph]; exact h.close

def Signal (B : ExtendedBackground) (P : GroupSystem n) (A C : ℝ) (i : Fin n)
    (f : ℝ → R3) := (f = 0 ∧ ∀ j, i ≠ j → ¬hard B A P i j) ∨
    ∃ j p, i ≠ j ∧ hard B A P i j ∧ Prediction B P C i j p ∧ f = force n B.T p

end Kick

end
end CoulombR3.Section3.TreeVolume

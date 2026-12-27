import CoulombR3.Section3.SpeedScale
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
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
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}

def FeeM (r : Coordinates.Range) (M N : ℝ) := (1+2*bulkK0 r.β)*R (2*r.γ+M/2) N

def Bound (B : ExtendedBackground) (P : GroupSystem n) (i₀ : Fin n) (x : ℝ) :=
  ∀ s ∈ Icc 0 P.t₁, ‖unpaid B P i₀ s‖ ≤ x

lemma impulse (x : r.Prefixes B A P) (m : Scale r B A P) (hm : 0 ≤ M) (p : 1 ≤ (n:ℝ))
    (cap : ∀ j, i₀ ≠ j → bulkWeight P B.T A i₀ j ≤ (n:ℝ)^M) :
    Bound B P i₀ (FeeM r M n) := by
  intro s hs
  have ph := physical x.first
  obtain ⟨_,_,_,_,_,sys,_⟩ := x.first
  have each (j : Fin n) (hj : j ∈ strong r B A P i₀) :
      ‖∫ u in (0:ℝ)..s, Restoration.single P i₀ j u‖ ≤ R (2*r.γ+M/2) n := by
    have ne := (adj_strong.mp hj).1
    have v := norm_integral_bulkPairForce_sum_le sys i₀ {j} (by simpa using ne)
      hs.1 (hs.2.trans_eq sys.2.2.2.1)
    simp only [Finset.sum_singleton] at v
    rw [single_force ph]
    exact v.trans (m.trace M _ _ ne (cap j ne) _ hs)
  have a := (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ each)
  rw [nsmul_eq_mul] at a
  unfold FeeM
  rw [add_mul,one_mul]
  refine (norm_le_norm_sub_add ..).trans (add_le_add ?_ (a.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (m.card i₀).le)
      (Rp _ (zero_lt_one.trans_le p)).le)))
  rw [from_zero x (show i₀ ∉ strong r B A P i₀ from fun z => (adj_strong.mp z).1 rfl) hs]
  refine (m.rem i₀ s hs).trans (Real.rpow_le_rpow_of_exponent_le p ?_)
  linarith

lemma Bound.nonneg (h : Bound B P i₀ x) (ph : Physical P) : 0 ≤ x :=
  (norm_nonneg _).trans (h _ ⟨le_rfl,ph.nn⟩)

lemma Bound.increment (u : Bound B P i₀ x) (h : w.Prefixes B A P)
    (hs : s ∈ Icc 0 P.t₁) (ht : t₁ ∈ Icc 0 P.t₁) :
    ‖P.v i₀ t₁ - P.v i₀ s - (∫ r in s..t₁, fieldAt B P i₀ r)‖ ≤ 2 * x := by
  have p := physical h.first
  have e := (prefix_info h.first).2.2.2
  have a := (norm_sub_le ..).trans (add_le_add (u _ ht) (u _ hs))
  have it := fc p e i₀
  rw [←intervalIntegral.integral_interval_sub_left
    (it.mono (uIcc_subset_Icc ⟨le_rfl,p.nn⟩ ht)).intervalIntegrable
    (it.mono (uIcc_subset_Icc ⟨le_rfl,p.nn⟩ hs)).intervalIntegrable,two_mul]
  unfold unpaid at a
  convert a using 2
  abel

end
end CoulombR3.Section3.VelocityTest

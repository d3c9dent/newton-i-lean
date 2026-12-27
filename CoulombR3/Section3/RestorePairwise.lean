import CoulombR3.Section3.RestoreIndividual
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

variable {i₀ j₀ l : Fin n} {s t₀ u : ℝ}

variable {η : ℝ} {S : Finset (Fin n)}

lemma sub_copies (x : w.Prefixes B A P) (x' : w.Prefixes B A Q)
    (m : Ready w B A η P) (m' : Ready w B A η Q) (h : i₀ ∉ S)
    (o : untouched w B A η P i₀ S) (o' : untouched w B A η Q i₀ S)
    (bd : w.β ≤ η) (n1 : 1 ≤ (n:ℝ))
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖resid B P Q i₀ s u - (∑ j ∈ S, ∫ t in s..u, kick P Q i₀ j t)‖ ≤
      4 * restFee w η n S.card := by
  have a := physical x.first
  have b := physical x'.first
  have sp := (uIcc_subset_Icc hs hu).trans PinMoment.left
  have sq := (uIcc_subset_Icc hs hu).trans PinMoment.right
  have f := ((fc a (prefix_info x.first).2.2.2 i₀).mono sp).intervalIntegrable (μ:=volume)
  have g := ((fc b (prefix_info x'.first).2.2.2 i₀).mono sq).intervalIntegrable (μ:=volume)
  have law (j) : (∫ t in s..u, kick P Q i₀ j t) =
      (∫ t in s..u, single P i₀ j t) - ∫ t in s..u, single Q i₀ j t :=
    intervalIntegral.integral_sub ((one_cont a i₀ j).mono sp).intervalIntegrable
      ((one_cont b i₀ j).mono sq).intervalIntegrable
  have fe : (∫ t in s..u, bg B P Q i₀ t) =
      (∫ t in s..u, fieldAt B P i₀ t) - ∫ t in s..u, fieldAt B Q i₀ t :=
    intervalIntegral.integral_sub f g
  have d := (norm_sub_le ..).trans (add_le_add
    (individual x m h o bd n1 (PinMoment.left hs) (PinMoment.left hu))
    (individual x' m' h o' bd n1 (PinMoment.right hs) (PinMoment.right hu)))
  unfold resid dv
  simp_rw [fe,law,Finset.sum_sub_distrib]
  convert d using 1
  · congr 1; abel
  ring

lemma ordinary_charge (x : w.Prefixes B A P) (m : Ready w B A η P) (ne : i₀ ≠ j₀)
    (h : bulkWeight P B.T A i₀ j₀ ≤ (n:ℝ)^η)
    (hs : s ∈ Icc 0 P.t₁) (hu : u ∈ Icc 0 P.t₁) :
    ‖∫ t in s..u, single P i₀ j₀ t‖ ≤ 2*R η n := by
  have ph := physical x.first
  obtain ⟨_,_,_,_,s₀,sys,_⟩ := x.first
  have e : single P i₀ j₀ = bulkPairForce P i₀ j₀ := by
    funext t; unfold bulkPairForce single edgeX; rw [ph.size]
  have a (v) (hv : v ∈ Icc 0 P.t₁) : ‖∫ t in (0:ℝ)..v, single P i₀ j₀ t‖ ≤ R η n := by
    rw [e]
    have q := norm_integral_bulkPairForce_sum_le sys i₀ {j₀} (by simpa using ne)
      hv.1 (hv.2.trans_eq sys.2.2.2.1)
    simp only [Finset.sum_singleton] at q
    exact q.trans (m.trace i₀ j₀ ne h v hv)
  have c := one_cont ph i₀ j₀
  rw [← intervalIntegral.integral_interval_sub_left
    (c.mono (uIcc_subset_Icc ⟨le_rfl,ph.nn⟩ hu)).intervalIntegrable
    (c.mono (uIcc_subset_Icc ⟨le_rfl,ph.nn⟩ hs)).intervalIntegrable,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (a u hu) (a s hs))

end
end CoulombR3.Section3.Restoration

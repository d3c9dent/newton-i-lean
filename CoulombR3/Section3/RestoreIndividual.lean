import CoulombR3.Section3.RestoreRemainder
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

def unpaid (B : ExtendedBackground) (P : GroupSystem n) (i : Fin n) (u : ℝ) :=
  P.v i u - P.v i 0 - ∫ t in (0:ℝ)..u, fieldAt B P i t

lemma from_zero (x : w.Prefixes B A P) (h : i₀ ∉ S) (ht : u ∈ Icc 0 P.t₁) :
    unpaid B P i₀ u - (∑ j ∈ S, ∫ t in (0:ℝ)..u, single P i₀ j t) =
      bulkRemainderIntegral B.toVlasovBackground P i₀ S u := by
  have ph := physical x.first
  have b := (prefix_info x.first).2.2.2
  obtain ⟨_,_,_,_,s₀,sys,_⟩ := x.first
  have f := sys.2.2.2.1
  have m : u ∈ Icc 0 s₀ := ⟨ht.1,ht.2.trans_eq f⟩
  have arc := uIcc_subset_Icc (show (0:ℝ) ∈ Icc 0 s₀ from ⟨le_rfl,sys.1⟩) m
  have x₀ : uIcc 0 u ⊆ Icc 0 P.t₁ := uIcc_subset_Icc ⟨le_rfl,ph.nn⟩ ht
  have h₀ : unpaid B P i₀ u = bulkRemainderIntegral B.toVlasovBackground P i₀ ∅ u := by
    let F := Finset.univ.filter (fun j => j ≠ i₀)
    have j : IntervalIntegrable (fun t => ∑ j ∈ F, bulkPairForce P i₀ j t) volume 0 u :=
      (intervalIntegrable_bulkPairForce_sum sys i₀ F (by simp [F])).mono_set
        (by rw [uIcc_of_le sys.1]; exact arc)
    have l := ((fc ph b i₀).mono x₀).intervalIntegrable (μ:=volume)
    unfold unpaid
    rw [physical_v_sub_eq sys i₀ ⟨le_rfl,sys.1⟩ m,← intervalIntegral.integral_sub j l]
    apply intervalIntegral.integral_congr
    intro t _
    simp [bulkRemainderIntegrand,fieldAt,F]
  have eq := bulkRemainderIntegral_eq_add_of_subset sys i₀ (Finset.empty_subset S) h m
  have same (j) : bulkPairForce P i₀ j = single P i₀ j := by
    funext t; unfold bulkPairForce single edgeX; rw [ph.size]
  have sub : S.filter (fun j => j ∉ (∅ : Finset (Fin n))) = S := by simp
  rw [sub] at eq
  simp_rw [same] at eq
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    ((one_cont ph i₀ j).mono x₀).intervalIntegrable)] at eq
  rw [h₀,eq,add_sub_cancel_right]

lemma individual (x : w.Prefixes B A P) (m : Ready w B A η P) (h : i₀ ∉ S)
    (o : untouched w B A η P i₀ S) (bd : w.β ≤ η) (n1 : 1 ≤ (n:ℝ))
    (hs : s ∈ Icc 0 P.t₁) (hu : u ∈ Icc 0 P.t₁) :
    ‖P.v i₀ u - P.v i₀ s - (∫ r in s..u, fieldAt B P i₀ r) -
      ∑ j ∈ S, ∫ r in s..u, single P i₀ j r‖ ≤ 2*restFee w η n S.card := by
  have ph := physical x.first
  have b := (prefix_info x.first).2.2.2
  have arc {f : ℝ → R3} (c : ContinuousOn f (Icc 0 P.t₁)) :
      (∫ r in s..u, f r) = (∫ r in (0:ℝ)..u, f r) - ∫ r in (0:ℝ)..s, f r :=
    eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
      (c.mono (uIcc_subset_Icc ⟨le_rfl,ph.nn⟩ hs)).intervalIntegrable
      (c.mono (uIcc_subset_Icc hs hu)).intervalIntegrable)
  simp_rw [arc (fc ph b i₀),fun j => arc (one_cont ph i₀ j),Finset.sum_sub_distrib]
  rw [two_mul]
  have q := (norm_sub_le ..).trans (add_le_add (oneward x m h o bd n1 hu) (oneward x m h o bd n1 hs))
  rw [← from_zero x h hu,← from_zero x h hs] at q
  unfold unpaid at q
  convert q using 2
  abel

end
end CoulombR3.Section3.Restoration

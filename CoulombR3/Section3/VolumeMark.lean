import CoulombR3.Section3.VolumeTrace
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


variable {N T R c a A r u q t y s p d : ℝ} {z z' : PhasePoint}


structure Mark (N R : ℝ) (z : PhasePoint) : Prop where
  big : 3 ≤ N
  rad : 1 ≤ R
  pos : 0 < ‖z.1‖
  low : N^(-(1/3:ℝ)) ≤ scale N z
  max : ‖z.1‖ ≤ R
  vel : ‖z.2‖ ≤ R

lemma mark_of_ranges {P : GroupSystem n} {B : VlasovBackground} {β : ℝ}
    {i j : Fin n} (pn : 3 ≤ P.N) (h : Ranges P B A β i j t) :
    Mark P.N (spanR B β) (phaseDiff P i j t) :=
  ⟨pn,(boundsR B β).1,lt_of_lt_of_le (div_pos (boundsR B β).2 P.hN) h.phase.1,
    h.lower,h.phase.2.1,h.phase.2.2⟩

namespace Mark
variable (m : Mark N R z)
include m

lemma npos : 0 < N := by linarith [m.big]
lemma large : 1 ≤ Real.log N := (one_lt_log_of_three_le m.big).le
lemma rpos : 0 < R := by linarith [m.rad]
lemma qp : 0 < scale N z := (Real.rpow_pos_of_pos m.npos _).trans_le m.low
lemma q1 : scale N z ≤ 1 := (FreePin.q_bounds m.pos (norm_nonneg _) m.rad m.vel).2.1
lemma uq : ‖z.2‖ ≤ R * scale N z :=
  (FreePin.q_bounds m.pos (norm_nonneg _) m.rad m.vel).2.2

lemma rq : ‖z.1‖ ≤ R * scale N z := by
  unfold scale FreePin.q
  rw [mul_min_of_nonneg _ _ m.rpos.le,mul_one]
  refine le_min m.max ?_
  have h := inv_nonneg.mpr (Real.sqrt_nonneg (N*‖z.1‖))
  exact (show ‖z.1‖ ≤ ‖z.1‖ + ‖z.2‖ + (Real.sqrt (N*‖z.1‖))⁻¹ by
    linarith [norm_nonneg z.2]).trans (le_mul_of_one_le_left (by positivity) m.rad)

lemma logq : 1+|Real.log (scale N z)| ≤ 2 * Real.log N := by
  have p := Real.log_le_log (Real.rpow_pos_of_pos m.npos _) m.low
  rw [Real.log_rpow m.npos] at p
  rw [abs_of_nonpos (Real.log_nonpos m.qp.le m.q1)]
  linarith [m.large]

lemma band_pos (ap : 0 < a) : 0 < band N a z := lt_min ap (div_pos m.pos m.qp)

lemma band_lo (ap : 0 < a) :
    ‖z.1‖ ≤ (1+R/a)*band N a z*scale N z := by
  let Q := scale N z
  have qp := m.qp
  have rp := m.rpos
  change ‖z.1‖ ≤ (1+R/a)*min a (‖z.1‖/scale N z)*scale N z
  rcases le_total a (‖z.1‖/scale N z) with f|f
  · rw [min_eq_left f,add_mul,one_mul,div_mul_cancel₀ _ ap.ne']
    nlinarith [m.rq]
  rw [min_eq_right f,mul_assoc,div_mul_cancel₀ _ qp.ne']
  exact le_mul_of_one_le_left (norm_nonneg _) (by simp; positivity)

lemma start_bound (ap : 0 < a) :
    start N a z ≤ (1+R/a) / (‖z.1‖^3 * scale N z) := by
  have q := m.qp
  have p := m.pos
  have f := m.band_pos ap
  change (band N a z * ‖z.1‖^2 * scale N z^2)⁻¹ ≤ _
  have h := m.band_lo ap
  field_simp at h ⊢
  linarith

lemma out_bound (tp : 0 < T) :
    out N (blockLen T N) z ≤ ((2/T*R+4)*Real.log N ^ 2) / (‖z.1‖^3 * scale N z) := by
  have hm := blockCount_pos m.big
  have q := m.qp
  have p := m.pos
  have r := m.rpos
  have l := m.large
  have lp : 0 < Real.log N := by linarith
  have hm' : (blockCount N : ℝ) ≤ 2 * Real.log N ^ 2 := by
    unfold blockCount; nlinarith [Nat.ceil_lt_add_one lp.le]
  rw [add_mul,add_div]
  apply add_le_add
  · unfold blockLen
    have hh := mul_le_mul hm' (mul_le_mul m.max m.q1 q.le r.le) (by positivity) (by positivity)
    field_simp
    linarith
  · change (1 + |Real.log (scale N z)|)^2 / (‖z.1‖^3 * scale N z) ≤ _
    exact div_le_div_of_nonneg_right (by
      have a := pow_le_pow_left₀ (by positivity) m.logq 2
      change (1 + |Real.log (scale N z)|)^2 ≤ _
      linarith) (by positivity)

end Mark

end
end CoulombR3.Section3.TreeVolume

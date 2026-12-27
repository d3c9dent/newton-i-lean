import CoulombR3.Section3.CoordinatesBlock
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


open SimpleGraph Sync Exterior Reduction.Blocks PinMoment Layout
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {τ : Pins.Times n}
  {M : SimpleGraph H.verts} {L : Layout H.verts} {d : H.verts → ℕ}
  {C B ε ν : ℝ} {i j l p : H.verts} {t u : ℝ} {x : R3}

namespace Grid
variable (g : Grid T H L M d τ C B ε ν)
include g

variable {k : ℕ} {R : ℝ} {y : PhasePoint}


theorem paired_bound (hu : u ∈ common P Q) (i : H.verts) (hx : ‖x‖ ≤ 1)
    (hs : 1 ≤ (n:ℝ)^(6*ε)) (hb : 1 ≤ (n:ℝ)^(6*ε+3*ν))
    (k : ℕ) (j : H.verts) (a : Layout.paired M j) (l : (past M d j).card ≤ k)
    (t : ℝ) (ht : t ∈ common P Q) :
    ‖rz T L M u i x t j‖ ≤ ((n:ℝ)^(6*ε) * (n:ℝ)^(6*ε+3*ν))^k := by
  let S := (n:ℝ)^(6*ε)
  let R := (n:ℝ)^(6*ε+3*ν)
  have sp : 0 < S := zero_lt_one.trans_le hs
  have rp : 0 < R := zero_lt_one.trans_le hb
  have c : 1 ≤ S*R := one_le_mul_of_one_le_of_one_le hs hb
  induction k generalizing j t with
  | zero => exact ((past_pos d a).not_ge l).elim
  | succ k ih =>
    obtain ⟨b,h⟩ := a
    have hi : 1 ≤ (S*R)^k := one_le_pow₀ c
    rw [pow_succ]
    by_cases s : M.Reachable i j
    · apply (g.block_direct hu ht h s hx).trans
      exact (le_mul_of_one_le_left rp.le hs).trans (le_mul_of_one_le_left (by positivity) hi)
    apply (g.block_copy hu ht h s x).trans
    rw [show (S*R)^k * (S*R) = R * (S*(S*R)^k) by ring]
    apply mul_le_mul_of_nonneg_left _ rp.le
    have reg := T.ref_reg g.rooted g.fit
    by_cases v : Shut M j (L.column T.ha (T.ref M) u i x (L.anchor j))
    · unfold rz; rw [v _ .rfl,norm_zero]; positivity
    obtain ⟨q,p,m,r,_,e,_⟩ := g.rooted.predecessor g.fit reg u i x v
    have less := (g.rooted.past_lt ⟨b,h⟩ m r e).trans_le l
    unfold rz
    rw [g.rooted.copy g.fit reg r.symm e]
    exact g.all_blocks hu i hx hi hs ih p (Nat.le_of_lt_succ less) (g.shape j)

theorem Gzero {G : ℕ} (h : (edges M).card ≤ G) (he : 0 ≤ ε) (hv : 0 ≤ ν) :
    L.Bound T.ha (T.ref M) ((n:ℝ)^(100*((G:ℝ)+1)*(ε+ν))) := by
  have n3 := T.size
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have s : 1 ≤ (n:ℝ)^(6*ε) := Real.one_le_rpow hn (by positivity)
  have b : 1 ≤ (n:ℝ)^(6*ε+3*ν) := Real.one_le_rpow hn (by positivity)
  refine ⟨by positivity,?_⟩
  intro u hu i x hx t ht j
  have m := Ioo_subset_Icc_self hu.1
  apply reference_response_bound (G:=G) (C_dup:=1) hn he hv (Real.one_le_rpow hn he)
  have e := g.all_blocks m i hx (one_le_pow₀ (n:=G) (one_le_mul_of_one_le_of_one_le s b)) s
    (g.paired_bound m i hx s b G) j ((full_past M d j).trans h) ht
  exact e.trans_eq (by rw [mul_pow,pow_succ];ring)

end Grid

end
end CoulombR3.Section3.Coordinates

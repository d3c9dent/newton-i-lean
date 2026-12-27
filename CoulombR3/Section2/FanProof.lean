import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import CoulombR3.Section1.BulkProof
import CoulombR3.Section1.ProbeGrid
import CoulombR3.Section2.Fan

/-!
# Section 2.2: Proposition `p:fan` on the particle graph

`Paths.lean` and `Fan.lean` compare the exponents. This file puts those comparisons on the
physical graph and on the characteristic sample.

* A family of `m₀` internally disjoint present paths, each carrying one strong edge at an
  internal vertex, produces a tree whose weight exceeds `N²`.
* The Gronwall factor in `(eq:shift)` is at most `b₀` for every large `N`.
* The phase-space probability that one characteristic meets a fixed path in a ball of
  radii `p` and `q` is at most `Cf (4π/3)² p³ q³`.
* A nonexceptional particle, with the strong-impulse term switched off, stays within `b₀`
  of its free characteristic.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open MeasureTheory Set

namespace CoulombR3
namespace Section2

open Section1

/-! ### Half as many strong edges still contradict `N²` -/

/-- The same contradiction as `fan_exceptional_tree_weight_false`, with only `m₀ / 2`
strong edges. A spanning forest of the chosen strong edges has at least this many edges. -/
theorem fan_exceptional_tree_weight_false_half
    {ι : Type*} [DecidableEq ι] (N : ℝ) (hN : 1 < N)
    (D S : Finset ι) (w : ι → ℝ)
    (hS : S ⊆ D) (hSc : m0 ≤ 2 * S.card) (hDc : D.card ≤ 301 * m0)
    (hstrong : ∀ e ∈ S, N ^ beta0 ≤ w e)
    (hpresent : ∀ e ∈ D, N ^ (-alpha0) ≤ w e)
    (hprod : ∏ e ∈ D, w e ≤ N ^ (2 : ℝ)) : False := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hpresent' : ∀ e ∈ D \ S, N ^ (-alpha0) ≤ w e :=
    fun e he => hpresent e (Finset.mem_sdiff.mp he).1
  have hlow := tree_weight_lower N beta0 alpha0 D S w hN0 beta0_pos.le alpha0_pos.le
    hS hstrong hpresent'
  have hScR : (m0 : ℝ) / 2 ≤ (S.card : ℝ) := by
    have hcast : (m0 : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hSc
    linarith
  have hDS : ((D \ S).card : ℝ) ≤ (301 * m0 : ℝ) := by
    have hsub : (D \ S).card ≤ D.card :=
      Finset.card_le_card (Finset.sdiff_subset (s := D) (t := S))
    exact_mod_cast hsub.trans hDc
  have hExp : (2 : ℝ) < beta0 * (S.card : ℝ) + (-alpha0) * ((D \ S).card : ℝ) := by
    have hbase : (2 : ℝ) < (beta0 / 2 - 301 * alpha0) * (m0 : ℝ) := fan_exponent_gt_two
    have hSle : beta0 * ((m0 : ℝ) / 2) ≤ beta0 * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hScR beta0_pos.le
    have hDle : (-alpha0) * (301 * m0 : ℝ) ≤ (-alpha0) * ((D \ S).card : ℝ) :=
      mul_le_mul_of_nonpos_left hDS (neg_nonpos.mpr alpha0_pos.le)
    have hrewrite : (beta0 / 2 - 301 * alpha0) * (m0 : ℝ) =
        beta0 * ((m0 : ℝ) / 2) + (-alpha0) * (301 * m0 : ℝ) := by ring
    linarith
  have hgt : N ^ (2 : ℝ) <
      N ^ (beta0 * (S.card : ℝ) + (-alpha0) * ((D \ S).card : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt hN hExp
  exact not_lt.mpr hprod (lt_of_lt_of_le hgt hlow)

/-! ### Present walks -/

/-- A walk of length `nEdge ∈ [2, 300]`. The endpoints may coincide; internal vertices
are pairwise distinct. -/
structure FanWalk (N : ℕ) where
  nEdge : ℕ
  vert : Fin (nEdge + 1) → Fin N
  hn : 2 ≤ nEdge ∧ nEdge ≤ 300
  hcons : ∀ i : Fin nEdge, vert i.castSucc ≠ vert i.succ
  hinternal : ∀ i j : Fin (nEdge + 1),
    0 < i.val → i.val < nEdge → 0 < j.val → j.val < nEdge → i ≠ j → vert i ≠ vert j

namespace FanWalk

variable {N : ℕ} (W : FanWalk N)

/-- An internal vertex is strictly between the two endpoints. -/
def IsInternal (i : Fin (W.nEdge + 1)) : Prop :=
  0 < i.val ∧ i.val < W.nEdge

/-- The internal vertices of the walk, as indices. -/
noncomputable def internalIdx : Finset (Fin (W.nEdge + 1)) :=
  Finset.univ.filter fun i => W.IsInternal i

lemma internalIdx_card : W.internalIdx.card ≤ 299 := by
  classical
  let S : Type := {i : Fin (W.nEdge + 1) // W.IsInternal i}
  have hcard : Fintype.card S = W.internalIdx.card := by
    rw [Fintype.card_subtype]
    rfl
  let f : S → Fin 299 := fun i => ⟨i.1.val - 1, by
    have hi := i.2
    have hn := W.hn.2
    simp only [IsInternal] at hi
    omega⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Fin.ext
    have hval := congrArg Fin.val h
    simp only [f] at hval
    have ha := a.2
    have hb := b.2
    simp only [IsInternal] at ha hb
    omega
  have hle : Fintype.card S ≤ 299 := by
    simpa using Fintype.card_le_of_injective f hinj
  rwa [hcard] at hle

end FanWalk

/-- The extended tree bound `(eq:largertree)`: every tree on at most `302 m₀` edges has
weight product at most `R`. -/
def FanExtendedTree {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hw : ∀ i j, w i j = w j i) (R : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ 302 * m0 + 1 →
    ∀ (Gr : SimpleGraph (Fin m)) (φ : Fin m → Fin N),
      Function.Injective φ → Gr.IsTree →
        weightTreeProduct w hw Gr φ ≤ R

/-! ### The phase error is at most `b₀` -/

lemma fan_shift_prefactor {N : ℕ} (hN : 1 < N) :
    probeLog N * Real.sqrt (probeH N) * probeH N =
      (probeLog N) ^ (-(1 / 5 : ℝ)) := by
  have hL : 0 < probeLog N := probeLog_pos hN
  have hh : 0 < probeH N := probeH_pos hN
  have h32 : Real.sqrt (probeH N) * probeH N = (probeH N) ^ ((3 : ℝ) / 2) := by
    calc Real.sqrt (probeH N) * probeH N
        = (probeH N) ^ (1 / 2 : ℝ) * probeH N := by rw [Real.sqrt_eq_rpow]
      _ = (probeH N) ^ (1 / 2 : ℝ) * (probeH N) ^ (1 : ℝ) := by
          congr 1
          exact (Real.rpow_one _).symm
      _ = (probeH N) ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add hh _ _).symm
      _ = (probeH N) ^ ((3 : ℝ) / 2) := by
          congr 1
          ring
  calc probeLog N * Real.sqrt (probeH N) * probeH N
      = probeLog N * (Real.sqrt (probeH N) * probeH N) := by ring
    _ = probeLog N * (probeH N) ^ ((3 : ℝ) / 2) := by rw [h32]
    _ = probeLog N * ((probeLog N) ^ (-(4 / 5 : ℝ))) ^ ((3 : ℝ) / 2) := by rw [probeH]
    _ = probeLog N * (probeLog N) ^ ((-(4 / 5 : ℝ)) * ((3 : ℝ) / 2)) := by
        congr 1
        exact (Real.rpow_mul hL.le _ _).symm
    _ = probeLog N * (probeLog N) ^ (-(6 / 5 : ℝ)) := by
        congr 1
        ring_nf
    _ = (probeLog N) ^ (1 : ℝ) * (probeLog N) ^ (-(6 / 5 : ℝ)) := by
        congr 1
        exact (Real.rpow_one _).symm
    _ = (probeLog N) ^ ((1 : ℝ) + -(6 / 5 : ℝ)) := (Real.rpow_add hL _ _).symm
    _ = (probeLog N) ^ (-(1 / 5 : ℝ)) := by
        congr 1
        ring_nf

lemma fan_inner_factor {N : ℝ} (hN : 0 < N) :
    fanInner N = N ^ (-(1 / 2 : ℝ) + gamma0) * N ^ gamma0 := by
  unfold fanInner
  rw [← Real.rpow_add hN]
  congr 1
  ring

/-- The Gronwall factor in `(eq:shift)` is at most `b₀` on `[0, 1]` for every large `N`. -/
theorem eventually_fan_shift_le_inner (C1 L0 : ℝ) (hC1 : 0 ≤ C1) (hL0 : 0 ≤ L0) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 + L0 * Real.exp L0) * C1 * probeLog N * Real.sqrt (probeH N) * probeH N *
        bulkRho N gamma0 t ≤ fanInner (N : ℝ) := by
  let K : ℝ := (1 + L0 * Real.exp L0) * C1
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hKdef : K = (1 + L0 * Real.exp L0) * C1 := rfl
  let M : ℝ := max 1 (max ((2 / gamma0) ^ (5 : ℕ)) (2 * Real.log (K + 1) / gamma0))
  refine ⟨max 3 (Nat.ceil (Real.exp M)), le_max_left _ _, ?_⟩
  intro N hN t _ht0 ht1
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNlt : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNexp : Real.exp M ≤ (N : ℝ) := by
    have hceil : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (Real.exp M) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right 3 (Nat.ceil (Real.exp M))) hN
    exact hceil.trans hcast
  have hlogM : M ≤ probeLog N := by
    rw [probeLog]
    exact (Real.le_log_iff_exp_le hNpos).2 hNexp
  have hlog1 : (1 : ℝ) ≤ probeLog N := le_trans (le_max_left _ _) hlogM
  have hbig : (2 / gamma0) ^ (5 : ℕ) ≤ probeLog N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right (1 : ℝ) _) hlogM)
  have hlogterm : 2 * Real.log (K + 1) / gamma0 ≤ probeLog N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right (1 : ℝ) _) hlogM)
  have hfifth : ((2 / gamma0) ^ (5 : ℕ)) ^ (-(1 / 5 : ℝ)) = gamma0 / 2 := by
    rw [← Real.rpow_natCast (2 / gamma0) 5,
      ← Real.rpow_mul (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) gamma0_pos.le)]
    have hcoe : ((5 : ℕ) : ℝ) * (-(1 / 5 : ℝ)) = -1 := by norm_num
    rw [hcoe, Real.rpow_neg_one]
    field_simp [gamma0_pos.ne']
  have hdec : (probeLog N) ^ (-(1 / 5 : ℝ)) ≤ gamma0 / 2 := by
    have hpos5 : 0 < (2 / gamma0) ^ (5 : ℕ) :=
      pow_pos (div_pos (by norm_num) gamma0_pos) 5
    calc (probeLog N) ^ (-(1 / 5 : ℝ))
        ≤ ((2 / gamma0) ^ (5 : ℕ)) ^ (-(1 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hpos5 hbig (by norm_num)
      _ = gamma0 / 2 := hfifth
  have hpow : (probeLog N) ^ ((4 : ℝ) / 5) ≤ (gamma0 / 2) * probeLog N := by
    have hsplit : (probeLog N) ^ ((4 : ℝ) / 5) =
        probeLog N * (probeLog N) ^ (-(1 / 5 : ℝ)) := by
      have hsum : (4 : ℝ) / 5 = 1 + -(1 / 5 : ℝ) := by ring
      calc (probeLog N) ^ ((4 : ℝ) / 5)
          = (probeLog N) ^ (1 + -(1 / 5 : ℝ)) := by rw [hsum]
        _ = (probeLog N) ^ (1 : ℝ) * (probeLog N) ^ (-(1 / 5 : ℝ)) :=
            Real.rpow_add (probeLog_pos hNlt) _ _
        _ = probeLog N * (probeLog N) ^ (-(1 / 5 : ℝ)) := by rw [Real.rpow_one]
    calc (probeLog N) ^ ((4 : ℝ) / 5)
        = probeLog N * (probeLog N) ^ (-(1 / 5 : ℝ)) := hsplit
      _ ≤ probeLog N * (gamma0 / 2) :=
          mul_le_mul_of_nonneg_left hdec (probeLog_pos hNlt).le
      _ = (gamma0 / 2) * probeLog N := by ring
  have hunit : (gamma0 / 2) * ((2 : ℝ) / gamma0) = 1 := by
    field_simp [gamma0_pos.ne']
  have hlogK : Real.log (K + 1) ≤ (gamma0 / 2) * probeLog N := by
    have hmul : (gamma0 / 2) * (2 * Real.log (K + 1) / gamma0) =
        ((gamma0 / 2) * ((2 : ℝ) / gamma0)) * Real.log (K + 1) := by ring
    rw [hunit, one_mul] at hmul
    calc Real.log (K + 1)
        = (gamma0 / 2) * (2 * Real.log (K + 1) / gamma0) := hmul.symm
      _ ≤ (gamma0 / 2) * probeLog N :=
          mul_le_mul_of_nonneg_left hlogterm (div_nonneg gamma0_pos.le (by norm_num))
  have hExp : (K + 1) * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) ≤ (N : ℝ) ^ gamma0 := by
    have hlog_le : Real.log ((K + 1) * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5))) ≤
        Real.log ((N : ℝ) ^ gamma0) := by
      have hK1 : K + 1 ≠ 0 := by linarith
      simp only [probeLog] at hpow hlogK
      rw [Real.log_mul hK1 (Real.exp_ne_zero _), Real.log_exp, Real.log_rpow hNpos, probeLog]
      linarith
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hNpos _)).mp hlog_le
  have hinvh : (probeH N)⁻¹ = (probeLog N) ^ ((4 : ℝ) / 5) := by
    unfold probeH
    rw [Real.rpow_neg (probeLog_pos hNlt).le, inv_inv]
  have hexp_le : Real.exp (t / probeH N) ≤ Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (probeH_pos hNlt)]
    have hone : (probeLog N) ^ ((4 : ℝ) / 5) * probeH N = 1 := by
      rw [← hinvh, inv_mul_cancel₀ (probeH_pos hNlt).ne']
    rw [hone]
    exact ht1
  have hinv1 : (probeLog N) ^ (-(1 / 5 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by norm_num)
  have hLnn : 0 ≤ (probeLog N) ^ (-(1 / 5 : ℝ)) :=
    Real.rpow_nonneg (probeLog_pos hNlt).le _
  have hcoeff : K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp (t / probeH N) ≤
      (N : ℝ) ^ gamma0 := by
    calc K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp (t / probeH N)
        ≤ K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hK hLnn)
      _ ≤ K * 1 * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hinv1 hK
      _ = K * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) := by ring
      _ ≤ (K + 1) * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith
      _ ≤ (N : ℝ) ^ gamma0 := hExp
  have hrewrite : K * probeLog N * Real.sqrt (probeH N) * probeH N * bulkRho N gamma0 t =
      K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp (t / probeH N) *
        (N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0) := by
    calc K * probeLog N * Real.sqrt (probeH N) * probeH N * bulkRho N gamma0 t
        = K * (probeLog N * Real.sqrt (probeH N) * probeH N) * bulkRho N gamma0 t := by ring
      _ = K * (probeLog N) ^ (-(1 / 5 : ℝ)) * bulkRho N gamma0 t := by
          rw [fan_shift_prefactor hNlt]
      _ = K * (probeLog N) ^ (-(1 / 5 : ℝ)) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0) * Real.exp (t / probeH N)) := by
          rw [bulkRho]
      _ = K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp (t / probeH N) *
            (N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0) := by ring
  have hNnn : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0) := Real.rpow_nonneg hNpos.le _
  rw [← hKdef]
  rw [hrewrite]
  calc K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp (t / probeH N) *
        (N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0)
      ≤ (N : ℝ) ^ gamma0 * (N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0) :=
        mul_le_mul_of_nonneg_right hcoeff hNnn
    _ = fanInner (N : ℝ) := by
        rw [fan_inner_factor hNpos]
        ring

/-! ### Left-endpoint phase ball -/

/-- For a fixed time `t`, the probability that `Y_j(t)` lies within `rpos` of `X(t)` and
`U_j(t)` lies within `rvel` of `X'(t)` is at most
`Cf * (4π/3)² * rpos³ * rvel³`. -/
theorem fan_left_endpoint_prob
    (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3) {t rpos rvel : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) (hrpos : 0 ≤ rpos) (hrvel : 0 ≤ rvel) :
    S.P.real {ω : Ω | probeR X (fun u => S.Y j u ω) t ≤ rpos ∧
      ‖X' t - S.U j t ω‖ ≤ rvel} ≤
      B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 := by
  let Apos : Set R3 := Metric.closedBall (X t) rpos
  let Avel : Set R3 := Metric.closedBall (X' t) rvel
  let F : Set Ω := {ω | probeR X (fun u => S.Y j u ω) t ≤ rpos ∧
        ‖X' t - S.U j t ω‖ ≤ rvel}
  have hF_eq : F = (fun ω : Ω => (S.Y j t ω, S.U j t ω)) ⁻¹' (Apos ×ˢ Avel) := by
    ext ω
    simp [F, Apos, Avel, probeR, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hpair_meas : Measurable (fun ω : Ω => (S.Y j t ω, S.U j t ω)) :=
    (S.measurable_Y j t).prodMk (S.measurable_U j t)
  have hA_meas : MeasurableSet (Apos ×ˢ Avel) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hP_F : S.P F = phaseDensity (B.f t) (Apos ×ˢ Avel) := by
    rw [hF_eq, ← Measure.map_apply hpair_meas hA_meas, S.law_at_time j ht]
  have hdens := CharacteristicSample.phaseDensity_apply_le B ht hA_meas
  have hvol_ne_top : volume (Apos ×ˢ Avel) ≠ ⊤ := by
    change volume (Metric.closedBall (X t) rpos ×ˢ
      Metric.closedBall (X' t) rvel) ≠ ⊤
    rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_closedBall_fin_three]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hreal_dens : (phaseDensity (B.f t)).real (Apos ×ˢ Avel) ≤
      (ENNReal.ofReal B.Cf * volume (Apos ×ˢ Avel)).toReal := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne_top) hdens
  have hvol_real : (volume (Apos ×ˢ Avel)).toReal =
      (rpos ^ 3 * (Real.pi * 4 / 3)) * (rvel ^ 3 * (Real.pi * 4 / 3)) := by
    change (volume (Metric.closedBall (X t) rpos ×ˢ
      Metric.closedBall (X' t) rvel)).toReal = _
    rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_closedBall_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hrpos, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hrvel]
  calc S.P.real F = (phaseDensity (B.f t)).real (Apos ×ˢ Avel) := by
        rw [measureReal_def, measureReal_def, hP_F]
    _ ≤ (ENNReal.ofReal B.Cf * volume (Apos ×ˢ Avel)).toReal := hreal_dens
    _ = B.Cf * (volume (Apos ×ˢ Avel)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal B.hCf.le]
    _ = B.Cf * ((rpos ^ 3 * (Real.pi * 4 / 3)) * (rvel ^ 3 * (Real.pi * 4 / 3))) := by
        rw [hvol_real]
    _ = B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 := by ring

/-- For large `N`, the remainder density in `(eq:shift)` is at most `N^{-1/3}` on `[0, 1]`. -/
theorem eventually_fan_bulk_small (C1 : ℝ) (hC1 : 0 ≤ C1) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N gamma0 t ≤
        (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hν : (0 : ℝ) < (1 / 6 : ℝ) - 3 * gamma0 := by
    unfold gamma0
    norm_num
  obtain ⟨A, _, hEv⟩ :=
    eventually_const_mul_rpow_le (μ := 0) (ν := (1 / 6 : ℝ) - 3 * gamma0) (C := C1) hν hC1
  obtain ⟨Nlog, _, hlog⟩ := eventually_log_le_fanInner_power
  let thresh : ℝ := max ((1 / gamma0) ^ (5 : ℕ)) (max A Nlog)
  refine ⟨max 3 (Nat.ceil (Real.exp thresh)), le_max_left _ _, ?_⟩
  intro N hN t _ht0 ht1
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNlt : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNexp : Real.exp thresh ≤ (N : ℝ) := by
    have hceil : Real.exp thresh ≤ (Nat.ceil (Real.exp thresh) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (Real.exp thresh) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right 3 _) hN
    exact hceil.trans hcast
  have hlogM : thresh ≤ probeLog N := by
    rw [probeLog]
    exact (Real.le_log_iff_exp_le hNpos).2 hNexp
  have hfifth_le : (1 / gamma0) ^ (5 : ℕ) ≤ probeLog N :=
    le_trans (le_max_left _ _) hlogM
  have hlog_le_N : probeLog N ≤ (N : ℝ) := by
    rw [probeLog]
    have h := Real.add_one_le_exp (Real.log (N : ℝ))
    rw [Real.exp_log hNpos] at h
    linarith
  have hAle : A ≤ (N : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogM)).trans hlog_le_N
  have hNlog_le : Nlog ≤ (N : ℝ) :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogM)).trans hlog_le_N
  have hC_le : C1 ≤ (N : ℝ) ^ ((1 / 6 : ℝ) - 3 * gamma0) := by
    simpa [Real.rpow_zero] using hEv (N : ℝ) hAle
  have hlogγ : probeLog N ≤ (N : ℝ) ^ gamma0 := hlog (N : ℝ) hNlog_le
  have hprod : C1 * probeLog N ≤ (N : ℝ) ^ ((1 / 6 : ℝ) - 2 * gamma0) := by
    calc C1 * probeLog N
        ≤ (N : ℝ) ^ ((1 / 6 : ℝ) - 3 * gamma0) * (N : ℝ) ^ gamma0 :=
          mul_le_mul hC_le hlogγ (probeLog_pos hNlt).le (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ ((1 / 6 : ℝ) - 2 * gamma0) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          ring
  have hinvγ : 0 < 1 / gamma0 := div_pos one_pos gamma0_pos
  have hone5 : (1 : ℝ) ≤ (1 / gamma0) ^ (5 : ℕ) := by
    have hbase : (1 : ℝ) ≤ 1 / gamma0 := by
      rw [one_le_div gamma0_pos]
      unfold gamma0
      norm_num
    exact one_le_pow₀ hbase
  have hsqrt : Real.sqrt (probeH N) ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    unfold probeH
    exact Real.rpow_le_one_of_one_le_of_nonpos (hone5.trans hfifth_le) (by norm_num)
  have hinv : (probeLog N) ^ ((4 : ℝ) / 5) ≤ gamma0 * probeLog N := by
    have hroot : 1 / gamma0 ≤ (probeLog N) ^ ((1 : ℝ) / 5) := by
      have hpos5 : 0 ≤ (1 / gamma0) ^ (5 : ℕ) := pow_nonneg hinvγ.le 5
      have hpow := Real.rpow_le_rpow hpos5 hfifth_le (by norm_num : (0 : ℝ) ≤ 1 / 5)
      have hid : ((1 / gamma0) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = 1 / gamma0 := by
        rw [← Real.rpow_natCast (1 / gamma0) 5, ← Real.rpow_mul hinvγ.le]
        norm_num
      rw [← hid]
      exact hpow
    have hneg : (probeLog N) ^ (-(1 / 5 : ℝ)) ≤ gamma0 := by
      have hpos : 0 < (probeLog N) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos (probeLog_pos hNlt) _
      have hinv_le : ((probeLog N) ^ ((1 : ℝ) / 5))⁻¹ ≤ gamma0 := by
        calc ((probeLog N) ^ ((1 : ℝ) / 5))⁻¹ ≤ (1 / gamma0)⁻¹ :=
            (inv_le_inv₀ hpos (div_pos one_pos gamma0_pos)).mpr hroot
          _ = gamma0 := by field_simp
      simpa [Real.rpow_neg (probeLog_pos hNlt).le] using hinv_le
    calc (probeLog N) ^ ((4 : ℝ) / 5)
        = (probeLog N) ^ (-(1 / 5 : ℝ)) * probeLog N := by
          have hsum : (probeLog N) ^ ((4 : ℝ) / 5) =
              (probeLog N) ^ (-(1 / 5 : ℝ) + 1) := by
            congr 1
            ring
          rw [hsum, Real.rpow_add (probeLog_pos hNlt), Real.rpow_one]
      _ ≤ gamma0 * probeLog N :=
          mul_le_mul_of_nonneg_right hneg (probeLog_pos hNlt).le
  have hexp : Real.exp (t / probeH N) ≤ (N : ℝ) ^ gamma0 := by
    have hden : t / probeH N ≤ (probeLog N) ^ ((4 : ℝ) / 5) := by
      have hone : 1 / probeH N = (probeLog N) ^ ((4 : ℝ) / 5) := by
        unfold probeH
        rw [one_div, ← Real.rpow_neg (probeLog_pos hNlt).le]
        congr 1
        ring
      calc t / probeH N ≤ 1 / probeH N :=
          div_le_div_of_nonneg_right ht1 (probeH_pos hNlt).le
        _ = (probeLog N) ^ ((4 : ℝ) / 5) := hone
    rw [← Real.exp_log (Real.rpow_pos_of_pos hNpos _)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_rpow hNpos]
    calc t / probeH N ≤ (probeLog N) ^ ((4 : ℝ) / 5) := hden
      _ ≤ gamma0 * probeLog N := hinv
  have hrho : bulkRho N gamma0 t =
      (N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0) * Real.exp (t / probeH N) := by
    rw [bulkRho]
  have hbound : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N gamma0 t ≤
      C1 * probeLog N * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * gamma0) := by
    rw [hrho]
    have hnn : 0 ≤ C1 * probeLog N := mul_nonneg hC1 (probeLog_pos hNlt).le
    have hsqrt_mul : Real.sqrt (probeH N) * Real.exp (t / probeH N) ≤
        (N : ℝ) ^ gamma0 := by
      calc Real.sqrt (probeH N) * Real.exp (t / probeH N)
          ≤ 1 * Real.exp (t / probeH N) :=
            mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le
        _ = Real.exp (t / probeH N) := by ring
        _ ≤ (N : ℝ) ^ gamma0 := hexp
    calc C1 * probeLog N * Real.sqrt (probeH N) *
          ((N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0) * Real.exp (t / probeH N))
        = C1 * probeLog N * (Real.sqrt (probeH N) * Real.exp (t / probeH N)) *
            (N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0) := by ring
      _ ≤ C1 * probeLog N * (N : ℝ) ^ gamma0 * (N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
          exact mul_le_mul_of_nonneg_left hsqrt_mul hnn
      _ = C1 * probeLog N * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * gamma0) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]
          congr 1
          ring_nf
  refine hbound.trans ?_
  calc C1 * probeLog N * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * gamma0)
      ≤ (N : ℝ) ^ ((1 / 6 : ℝ) - 2 * gamma0) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * gamma0) :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        ring_nf

/-! ### Nonexceptional particles stay within `b₀` -/

/-- If the heaviest edge at `j` has weight at most `N^{β₀}`, the strong-impulse term in
`(eq:shift)` vanishes, and the position error is the Gronwall factor. -/
theorem fan_nonexceptional_position
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω}
    {ω : Ω} {s : ℝ} {P : GroupSystem N}
    (hP : IsPhysicalSystem B S ω s P)
    {A₀ C1 s' : ℝ} {G : SimpleGraph (Fin N)}
    (hN3 : 3 ≤ N) (hs'0 : 0 ≤ s') (hs's : s' ≤ s)
    (hcomp : ∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 beta0)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 beta0) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s' →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N gamma0 t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N gamma0 s' ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖)
    (hA₀ : 0 < A₀)
    (kmax : Fin N → Fin N) (hk_ne : ∀ j, kmax j ≠ j)
    (hk_max : ∀ j l, l ≠ j →
      bulkWeight P B.T A₀ j l ≤ bulkWeight P B.T A₀ j (kmax j))
    (hG : ∀ j l : Fin N, G.Adj j l → P.N ^ beta0 < bulkWeight P B.T A₀ j l)
    (j : Fin N) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s')
    (hW : bulkWeight P B.T A₀ j (kmax j) ≤ (N : ℝ) ^ beta0)
    (hInner : (1 + B.L0 * Real.exp B.L0) * C1 * probeLog N * Real.sqrt (probeH N) *
        probeH N * bulkRho N gamma0 t ≤ fanInner (N : ℝ)) :
    ‖P.x j t - S.Y j t ω‖ ≤ fanInner (N : ℝ) := by
  have hPN : P.N = (N : ℝ) := (isPhysical_facts hP).2.2.2.2.1
  have hle := bulk_shift_estimate_indicator (β := beta0) (γ := gamma0) (A₀ := A₀)
    (C1 := C1) (G := G) (s' := s') hP hN3 hs'0 hs's hcomp hC1 hrem hsmall hSupport
    hSep0 beta0_pos hA₀ kmax hk_ne hk_max hG j t ht
  have hnot : ¬ P.N ^ beta0 < bulkWeight P B.T A₀ j (kmax j) := by
    rw [hPN]
    exact not_lt.mpr hW
  rw [ite_eq_right hnot, mul_zero, add_zero] at hle
  refine hle.trans ?_
  simpa [mul_assoc] using hInner

/-- For large `N`, the remainder smallness and the Gronwall factor in
`fan_nonexceptional_position` hold on every physical interval `[0, s] ⊆ [0, 1]`. -/
theorem eventually_fan_nonexceptional_position
    (C1 : ℝ) (hC1 : 0 ≤ C1) (B : VlasovBackground) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
      N0 ≤ N →
      IsPhysicalSystem B S ω s P →
      ∀ {A₀ s' : ℝ} {G : SimpleGraph (Fin N)},
        0 ≤ s' → s' ≤ s →
        (∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 beta0) →
        (∀ (i : Fin N) (A : Finset (Fin N)),
          IsBulkAdmissible G (bulkK0 beta0) i A →
          ∀ t : ℝ, 0 ≤ t → t ≤ s' →
            ‖bulkRemainderIntegral B P i A t‖ ≤
              C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N gamma0 t) →
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
        (∀ i j : Fin N, i ≠ j →
          (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
        0 < A₀ →
        ∀ (kmax : Fin N → Fin N), (∀ j, kmax j ≠ j) →
          (∀ j l, l ≠ j →
            bulkWeight P B.T A₀ j l ≤ bulkWeight P B.T A₀ j (kmax j)) →
          (∀ j l : Fin N, G.Adj j l → P.N ^ beta0 < bulkWeight P B.T A₀ j l) →
          ∀ j t, t ∈ Icc (0 : ℝ) s' →
            bulkWeight P B.T A₀ j (kmax j) ≤ (N : ℝ) ^ beta0 →
            ‖P.x j t - S.Y j t ω‖ ≤ fanInner (N : ℝ) := by
  obtain ⟨Nsmall, hNsmall, hsmall⟩ := eventually_fan_bulk_small C1 hC1
  obtain ⟨Nshift, hNshift, hshift⟩ :=
    eventually_fan_shift_le_inner C1 B.L0 hC1 B.hL0
  refine ⟨max Nsmall Nshift, le_trans hNsmall (le_max_left _ _), ?_⟩
  intro N Ω _ S ω s P hN hP A₀ s' G hs'0 hs's hcomp hrem hSupport hSep0 hA₀
    kmax hk_ne hk_max hG j t ht hW
  have hNs : Nsmall ≤ N := le_trans (le_max_left _ _) hN
  have hNh : Nshift ≤ N := le_trans (le_max_right _ _) hN
  have hs1 : s' ≤ 1 := hs's.trans ((isPhysical_facts hP).2.1.trans B.hT_le_one)
  exact fan_nonexceptional_position hP (le_trans hNsmall hNs) hs'0 hs's hcomp hC1 hrem
    (hsmall N hNs s' hs'0 hs1) hSupport hSep0 hA₀ kmax hk_ne hk_max hG j t ht hW
    (hshift N hNh t ht.1 (ht.2.trans hs1))

/-! ### `m₀` exceptional paths cannot all be present -/

instance : NeZero m0 := ⟨by
  rw [m0]
  decide⟩

/-- The index set `Fin m`, sealed so elaboration does not reduce `List.finRange m₀`. -/
def fanIdx (m : ℕ) : Finset (Fin m) := Finset.univ

@[simp] theorem fanIdx_mem (m : ℕ) (k : Fin m) : k ∈ fanIdx m := by
  simp [fanIdx, Finset.mem_univ]

theorem fanIdx_eq_univ (m : ℕ) : fanIdx m = Finset.univ := rfl

theorem fanIdx_card (m : ℕ) : (fanIdx m).card = m := by
  simp [fanIdx, Finset.card_univ, Fintype.card_fin]

attribute [irreducible] fanIdx

set_option maxHeartbeats 4000000 in
/-- `m₀` internally disjoint present walks between the same endpoints, each with one
strong edge at an internal vertex, contradict the extended tree bound. -/
theorem fan_exceptional_family_false
    {N : ℕ} (w : Fin N → Fin N → ℝ) (hw : ∀ i j, w i j = w j i)
    (hN : 1 < (N : ℝ))
    (walks : Fin m0 → FanWalk N)
    (hsame0 : ∀ k, (walks k).vert 0 = (walks 0).vert 0)
    (hsame1 : ∀ k, (walks k).vert (Fin.last (walks k).nEdge) =
      (walks 0).vert (Fin.last (walks 0).nEdge))
    (hdisj : ∀ k₁ k₂ : Fin m0, k₁ ≠ k₂ →
      ∀ i : Fin ((walks k₁).nEdge + 1), (walks k₁).IsInternal i →
        ∀ j : Fin ((walks k₂).nEdge + 1), (walks k₂).IsInternal j →
          (walks k₁).vert i ≠ (walks k₂).vert j)
    (hpres : ∀ k : Fin m0, ∀ i : Fin (walks k).nEdge,
      (N : ℝ) ^ (-alpha0) ≤ w ((walks k).vert i.castSucc) ((walks k).vert i.succ))
    (hexc : ∀ k : Fin m0, ∃ i : Fin ((walks k).nEdge + 1), (walks k).IsInternal i ∧
      ∃ u : Fin N, u ≠ (walks k).vert i ∧ (N : ℝ) ^ beta0 < w ((walks k).vert i) u)
    (htree : FanExtendedTree w hw ((N : ℝ) ^ (2 : ℝ))) : False := by
  have hexcSpec : ∀ k, (walks k).IsInternal (Classical.choose (hexc k)) ∧
      ∃ u : Fin N, u ≠ (walks k).vert (Classical.choose (hexc k)) ∧
        (N : ℝ) ^ beta0 < w ((walks k).vert (Classical.choose (hexc k))) u :=
    fun k => Classical.choose_spec (hexc k)
  let excVert : Fin m0 → Fin N := fun k => (walks k).vert (Classical.choose (hexc k))
  let excNbr : Fin m0 → Fin N := fun k => Classical.choose (hexcSpec k).2
  have hexcNbr : ∀ k, excNbr k ≠ excVert k ∧
      (N : ℝ) ^ beta0 < w (excVert k) (excNbr k) := by
    intro k
    simpa [excNbr, excVert] using Classical.choose_spec (hexcSpec k).2
  have hexcInj : Function.Injective excVert := by
    intro k₁ k₂ h
    by_contra hne
    exact hdisj k₁ k₂ hne _ (hexcSpec k₁).1 _ (hexcSpec k₂).1 h
  let ends : Finset (Fin N) :=
    insert ((walks 0).vert 0) {(walks 0).vert (Fin.last (walks 0).nEdge)}
  let internals : Finset (Fin N) :=
    (fanIdx m0).biUnion fun k : Fin m0 => (walks k).internalIdx.image (walks k).vert
  let extras : Finset (Fin N) := (fanIdx m0).image excNbr
  let V : Finset (Fin N) := ends ∪ internals ∪ extras
  have hends : ends.card ≤ 2 := by
    have hle := Finset.card_insert_le ((walks 0).vert 0)
      ({(walks 0).vert (Fin.last (walks 0).nEdge)} : Finset (Fin N))
    have hs : Finset.card {(walks 0).vert (Fin.last (walks 0).nEdge)} = 1 :=
      Finset.card_singleton _
    have : ends.card ≤ 1 + 1 := by simpa [ends, hs] using hle
    omega
  have hint_one : ∀ k : Fin m0,
      ((walks k).internalIdx.image (walks k).vert).card ≤ 299 := by
    intro k
    exact (Finset.card_image_le).trans (walks k).internalIdx_card
  have hint : internals.card ≤ 299 * m0 := by
    have h1 : internals.card ≤
        ∑ k : Fin m0, ((walks k).internalIdx.image (walks k).vert).card := by
      have hle := Finset.card_biUnion_le
        (s := fanIdx m0)
        (t := fun k => (walks k).internalIdx.image (walks k).vert)
      simpa [internals, fanIdx_eq_univ] using hle
    have h2 : ∑ k : Fin m0, ((walks k).internalIdx.image (walks k).vert).card ≤
        ∑ _k : Fin m0, 299 := Finset.sum_le_sum fun k _ => hint_one k
    have h3 : ∑ _k : Fin m0, (299 : ℕ) = 299 * m0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_comm]
    exact h1.trans (h2.trans_eq h3)
  have hextras : extras.card ≤ m0 := by
    have hle := Finset.card_image_le (s := fanIdx m0) (f := excNbr)
    have hcard : (fanIdx m0).card = m0 := fanIdx_card m0
    have : extras.card ≤ (fanIdx m0).card := by
      simpa [extras] using hle
    rwa [hcard] at this
  have hVcard : V.card ≤ 300 * m0 + 2 := by
    have h12 : (ends ∪ internals).card ≤ ends.card + internals.card :=
      Finset.card_union_le ends internals
    have h123 : V.card ≤ (ends ∪ internals).card + extras.card := by
      simpa [V] using Finset.card_union_le (ends ∪ internals) extras
    have hsum : (299 : ℕ) * m0 + m0 = 300 * m0 := by
      calc (299 : ℕ) * m0 + m0 = 299 * m0 + 1 * m0 := by rw [Nat.one_mul]
        _ = (299 + 1) * m0 := by rw [← Nat.add_mul]
        _ = 300 * m0 := by norm_num
    calc V.card
        ≤ (ends ∪ internals).card + extras.card := h123
      _ ≤ ends.card + internals.card + extras.card := Nat.add_le_add_right h12 _
      _ ≤ 2 + 299 * m0 + m0 :=
          Nat.add_le_add (Nat.add_le_add hends hint) hextras
      _ = 300 * m0 + 2 := by
          rw [Nat.add_assoc, hsum, Nat.add_comm]
  let a0 : Fin N := (walks 0).vert 0
  let a1 : Fin N := (walks 0).vert (Fin.last (walks 0).nEdge)
  have hstart_ends : a0 ∈ ends := by
    unfold ends
    exact Finset.mem_insert_self a0 ({a1} : Finset (Fin N))
  have hstart_mem : a0 ∈ V :=
    Finset.mem_union_left extras (Finset.mem_union_left internals hstart_ends)
  have hlast_ends : a1 ∈ ends := by
    unfold ends
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a1)
  have hlast_mem : a1 ∈ V :=
    Finset.mem_union_left extras (Finset.mem_union_left internals hlast_ends)
  have hpath_mem : ∀ k (i : Fin ((walks k).nEdge + 1)), (walks k).vert i ∈ V := by
    intro k i
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      rw [hi, hsame0 k]
      exact hstart_mem
    · by_cases hiN : i.val = (walks k).nEdge
      · have hi : i = Fin.last (walks k).nEdge := Fin.ext (by
          rw [Fin.val_last]
          exact hiN)
        rw [hi, hsame1 k]
        exact hlast_mem
      · have hiLt := i.isLt
        have hinti : (walks k).IsInternal i := by
          refine ⟨?_, ?_⟩ <;> omega
        have hmemi : i ∈ (walks k).internalIdx := by
          rw [FanWalk.internalIdx]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinti⟩
        have himg : (walks k).vert i ∈ (walks k).internalIdx.image (walks k).vert :=
          Finset.mem_image.mpr ⟨i, hmemi, rfl⟩
        have hint_mem : (walks k).vert i ∈ internals :=
          Finset.mem_biUnion.mpr ⟨k, fanIdx_mem m0 k, himg⟩
        exact Finset.mem_union_left extras (Finset.mem_union_right ends hint_mem)
  have hextra_mem : ∀ k, excNbr k ∈ V := fun k =>
    Finset.mem_union_right (ends ∪ internals)
      (Finset.mem_image.mpr ⟨k, fanIdx_mem m0 k, rfl⟩)
  let Vtx := {x : Fin N // x ∈ V}
  let vAt (k : Fin m0) (i : Fin ((walks k).nEdge + 1)) : Vtx :=
    ⟨(walks k).vert i, hpath_mem k i⟩
  let idxLe (k : Fin m0) (j : ℕ) (hj : j ≤ (walks k).nEdge) :
      Fin ((walks k).nEdge + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let pathEdge : Fin N → Fin N → Prop := fun x y =>
    ∃ k : Fin m0, ∃ i : Fin (walks k).nEdge,
      s(x, y) = s((walks k).vert i.castSucc, (walks k).vert i.succ)
  let strongEdge : Fin N → Fin N → Prop := fun x y =>
    ∃ k : Fin m0, s(x, y) = s(excVert k, excNbr k)
  let G : SimpleGraph Vtx := {
    Adj := fun a b => a ≠ b ∧ (pathEdge a.1 b.1 ∨ strongEdge a.1 b.1)
    symm := by
      constructor
      intro a b h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with hpath | hstrong
      · rcases hpath with ⟨k, i, he⟩
        exact Or.inl ⟨k, i, (Sym2.eq_swap (a := b.1) (b := a.1)).trans he⟩
      · rcases hstrong with ⟨k, he⟩
        exact Or.inr ⟨k, (Sym2.eq_swap (a := b.1) (b := a.1)).trans he⟩
    loopless := by
      constructor
      intro a h
      exact h.1 rfl }
  let H : SimpleGraph Vtx := {
    Adj := fun a b => a ≠ b ∧ strongEdge a.1 b.1
    symm := by
      constructor
      intro a b h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with ⟨k, he⟩
      exact ⟨k, (Sym2.eq_swap (a := b.1) (b := a.1)).trans he⟩
    loopless := by
      constructor
      intro a h
      exact h.1 rfl }
  have hpathAdj : ∀ k (i : Fin (walks k).nEdge),
      G.Adj (vAt k i.castSucc) (vAt k i.succ) := by
    intro k i
    refine ⟨?_, Or.inl ⟨k, i, rfl⟩⟩
    intro heq
    exact (walks k).hcons i (congrArg Subtype.val heq)
  have hstrongAdj : ∀ k, G.Adj (vAt k (Classical.choose (hexc k)))
      ⟨excNbr k, hextra_mem k⟩ := by
    intro k
    refine ⟨?_, Or.inr ⟨k, rfl⟩⟩
    intro heq
    exact (hexcNbr k).1 (congrArg Subtype.val heq).symm
  have hreach_step : ∀ (k : Fin m0) (j : ℕ) (hj : j ≤ (walks k).nEdge),
      G.Reachable (vAt k 0) (vAt k (idxLe k j hj)) := by
    intro k j
    induction j with
    | zero =>
      intro hj
      simpa [show idxLe k 0 hj = 0 from Fin.ext rfl] using
        SimpleGraph.Reachable.refl (vAt k 0)
    | succ j ih =>
      intro hj
      have hj' : j ≤ (walks k).nEdge := Nat.le_of_succ_le hj
      have hjlt : j < (walks k).nEdge := Nat.lt_of_succ_le hj
      let i : Fin (walks k).nEdge := ⟨j, hjlt⟩
      have hadj := hpathAdj k i
      have hsrc : i.castSucc = idxLe k j hj' := Fin.ext rfl
      have hdst : i.succ = idxLe k (j + 1) hj := Fin.ext rfl
      rw [hsrc, hdst] at hadj
      exact (ih hj').trans (SimpleGraph.Adj.reachable hadj)
  let root : Vtx := vAt 0 0
  have hfrom0 : ∀ k, vAt k 0 = root := by
    intro k
    apply Subtype.ext
    simpa [vAt, root] using hsame0 k
  have hreach_all : ∀ a : Vtx, G.Reachable root a := by
    intro a
    rcases Finset.mem_union.mp a.2 with hleft | hex
    · rcases Finset.mem_union.mp hleft with hend | hintm
      · simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hend
        rcases hend with hstart | hlast
        · have ha : a = root := Subtype.ext (by simpa [root, vAt] using hstart)
          simpa [ha] using SimpleGraph.Reachable.refl root
        · have hreach := hreach_step 0 (walks 0).nEdge le_rfl
          rw [hfrom0 0] at hreach
          have hfin : Fin.last (walks 0).nEdge = idxLe 0 (walks 0).nEdge le_rfl :=
            Fin.ext (by simp [idxLe, Fin.val_last])
          have ha : a = vAt 0 (idxLe 0 (walks 0).nEdge le_rfl) := by
            apply Subtype.ext
            simpa [vAt, hfin] using hlast
          simpa [ha] using hreach
      · simp only [internals, Finset.mem_biUnion, Finset.mem_image] at hintm
        rcases hintm with ⟨k, _hk, i, hi, hi_eq⟩
        have hi' : (walks k).IsInternal i := by
          simpa [FanWalk.internalIdx, FanWalk.IsInternal] using hi
        have hle : i.val ≤ (walks k).nEdge := by
          have := hi'.2
          have := i.isLt
          omega
        have hreach := hreach_step k i.val hle
        rw [hfrom0 k] at hreach
        have hidx : i = idxLe k i.val hle := Fin.ext rfl
        have ha : a = vAt k i := Subtype.ext hi_eq.symm
        rw [← hidx] at hreach
        simpa [ha] using hreach
    · simp only [extras, Finset.mem_image] at hex
      rcases hex with ⟨k, _, hk⟩
      have hi := (hexcSpec k).1
      have hle : (Classical.choose (hexc k)).val ≤ (walks k).nEdge := by
        have := hi.2
        have := (Classical.choose (hexc k)).isLt
        omega
      have hreach := hreach_step k (Classical.choose (hexc k)).val hle
      rw [hfrom0 k] at hreach
      have hidx : idxLe k (Classical.choose (hexc k)).val hle =
          Classical.choose (hexc k) := Fin.ext rfl
      rw [hidx] at hreach
      have hadj := hstrongAdj k
      have htrans := hreach.trans (SimpleGraph.Adj.reachable hadj)
      have ha : a = ⟨excNbr k, hextra_mem k⟩ := Subtype.ext hk.symm
      simpa [ha] using htrans
  have hconn : G.Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨root, hreach_all⟩
  have hHG : H ≤ G := by
    intro a b hab
    exact ⟨hab.1, Or.inr hab.2⟩
  obtain ⟨F, hFH, hFacy, hFreach⟩ := H.exists_isAcyclic_reachable_eq_le
  obtain ⟨T, hFT, hTG, hTtree⟩ :=
    hconn.exists_isTree_le_of_le_of_isAcyclic (le_trans hFH hHG) hFacy
  let excI : Fin m0 → Vtx := fun k => vAt k (Classical.choose (hexc k))
  have hinjI : Function.Injective excI := by
    intro k₁ k₂ h
    apply hexcInj
    simpa [excI, vAt, excVert] using congrArg Subtype.val h
  have hdeg : ∀ k, 0 < F.degree (excI k) := by
    intro k
    let a := excI k
    let b : Vtx := ⟨excNbr k, hextra_mem k⟩
    have hHadj : H.Adj a b := by
      refine ⟨?_, ⟨k, rfl⟩⟩
      intro heq
      exact (hexcNbr k).1 (congrArg Subtype.val heq).symm
    have hreach : F.Reachable a b := by
      rw [hFreach]
      exact SimpleGraph.Adj.reachable hHadj
    obtain ⟨p⟩ := hreach
    have hne : a ≠ b := hHadj.1
    have hlen : 0 < p.length := by
      by_contra h0
      have hzero : p.length = 0 := Nat.eq_zero_of_not_pos h0
      have hab : a = b := by
        have hL : p.getVert p.length = b := p.getVert_length
        have hZ : p.getVert 0 = a := p.getVert_zero
        have hEq : p.getVert 0 = p.getVert p.length := by simp [hzero]
        exact hZ.symm.trans (hEq.trans hL)
      exact hne hab
    have hadj := p.adj_getVert_succ (by omega : 0 < p.length)
    rw [p.getVert_zero] at hadj
    exact (SimpleGraph.degree_pos_iff_exists_adj F a).2 ⟨p.getVert 1, hadj⟩
  have hSDeg : m0 ≤ 2 * F.edgeFinset.card := by
    let s : Finset Vtx := (fanIdx m0).image excI
    have hcard : s.card = m0 := by
      rw [Finset.card_image_of_injective _ hinjI, fanIdx_card]
    have hpoint : ∀ v, v ∈ s → 1 ≤ F.degree v := by
      intro v hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact Nat.succ_le_of_lt (hdeg k)
    have hsum : m0 ≤ ∑ v ∈ s, F.degree v := by
      have h1 : ∑ v ∈ s, (1 : ℕ) = s.card := by simp
      have hle := Finset.sum_le_sum fun v hv => hpoint v hv
      simpa [h1, hcard] using hle
    have hle_all : ∑ v ∈ s, F.degree v ≤ ∑ v, F.degree v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => Nat.zero_le _)
    have hhand : ∑ v, F.degree v = 2 * F.edgeFinset.card :=
      F.sum_degrees_eq_twice_card_edges
    omega
  let m := Fintype.card Vtx
  have hm_eq : m = V.card := by
    simpa only [m, Vtx] using (Fintype.card_coe V)
  have hm_le : m ≤ 302 * m0 + 1 := by
    have hm0 : 1 ≤ m0 := one_le_m0
    omega
  let ε : Fin m ≃ Vtx := (Fintype.equivFin Vtx).symm
  let φ : Fin m → Fin N := fun i => (ε i).1
  have hφ : Function.Injective φ := by
    intro i j h
    exact ε.injective (Subtype.ext h)
  let T' : SimpleGraph (Fin m) := T.comap ε
  let F' : SimpleGraph (Fin m) := F.comap ε
  have htree' : T'.IsTree :=
    (SimpleGraph.Iso.isTree_iff (SimpleGraph.Iso.comap ε T)).2 hTtree
  have hFT' : F' ≤ T' := by
    intro i j hij
    simpa [F', T', SimpleGraph.comap_adj] using hFT
      (by simpa [F', SimpleGraph.comap_adj] using hij)
  have hcardF : F'.edgeFinset.card = F.edgeFinset.card :=
    (SimpleGraph.Iso.comap ε F).card_edgeFinset_eq
  have hSDeg' : m0 ≤ 2 * F'.edgeFinset.card := by
    rw [hcardF]
    exact hSDeg
  have hDcard : T'.edgeFinset.card ≤ 301 * m0 := by
    have hcard : T'.edgeFinset.card + 1 = Fintype.card (Fin m) := htree'.card_edgeFinset
    have hfin : Fintype.card (Fin m) = m := by simp
    have hle : T'.edgeFinset.card + 1 ≤ 300 * m0 + 2 := by
      rw [hcard, hfin, hm_eq]
      exact hVcard
    have hm0 : 1 ≤ m0 := one_le_m0
    omega
  let wE : Sym2 (Fin m) → ℝ :=
    Sym2.lift ⟨fun i j => w (φ i) (φ j), fun i j => hw (φ i) (φ j)⟩
  have hstrong_w : ∀ e, e ∈ F'.edgeFinset → (N : ℝ) ^ beta0 ≤ wE e := by
    intro e he
    induction e using Sym2.ind with
    | mk i j =>
      have hadj : F'.Adj i j := by
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      have hFadj : F.Adj (ε i) (ε j) := by
        simpa [F', SimpleGraph.comap_adj] using hadj
      have hHadj : H.Adj (ε i) (ε j) := hFH hFadj
      rcases hHadj.2 with ⟨k, heq⟩
      have hge : (N : ℝ) ^ beta0 ≤ w (ε i).1 (ε j).1 := by
        have hlt := (hexcNbr k).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]
          exact le_of_lt hlt
        · rw [hx, hy, hw]
          exact le_of_lt hlt
      simpa [wE, φ, Sym2.lift_mk] using hge
  have hpresent_w : ∀ e, e ∈ T'.edgeFinset → (N : ℝ) ^ (-alpha0) ≤ wE e := by
    intro e he
    induction e using Sym2.ind with
    | mk i j =>
      have hadj : T'.Adj i j := by
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      have hTadj : T.Adj (ε i) (ε j) := by
        simpa [T', SimpleGraph.comap_adj] using hadj
      have hGadj : G.Adj (ε i) (ε j) := hTG hTadj
      have hge : (N : ℝ) ^ (-alpha0) ≤ w (ε i).1 (ε j).1 := by
        rcases hGadj.2 with ⟨k, i0, heq⟩ | ⟨k, heq⟩
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [hx, hy]
            exact hpres k i0
          · rw [hx, hy, hw]
            exact hpres k i0
        · rw [Sym2.eq_iff] at heq
          have hcomp : (N : ℝ) ^ (-alpha0) ≤ (N : ℝ) ^ beta0 :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hN)
              (by linarith [alpha0_pos, beta0_pos])
          have hpair : (N : ℝ) ^ beta0 ≤ w (ε i).1 (ε j).1 := by
            rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [hx, hy]
              exact le_of_lt (hexcNbr k).2
            · rw [hx, hy, hw]
              exact le_of_lt (hexcNbr k).2
          exact hcomp.trans hpair
      simpa [wE, φ, Sym2.lift_mk] using hge
  have hprod : ∏ e ∈ T'.edgeFinset, wE e ≤ (N : ℝ) ^ (2 : ℝ) := by
    have happ := htree m hm_le T' φ hφ htree'
    unfold weightTreeProduct at happ
    unfold wE
    exact happ
  have hSD : F'.edgeFinset ⊆ T'.edgeFinset := SimpleGraph.edgeFinset_mono hFT'
  exact fan_exceptional_tree_weight_false_half (N : ℝ) hN T'.edgeFinset F'.edgeFinset wE
    hSD hSDeg' hDcard hstrong_w hpresent_w hprod

/-- At most `m₀ - 1` internally disjoint present walks between one pair of endpoints can
each contain an exceptional internal vertex. -/
theorem fan_exceptional_family_card_le
    {N m : ℕ} (hmpos : 0 < m) (w : Fin N → Fin N → ℝ) (hw : ∀ i j, w i j = w j i)
    (hN : 1 < (N : ℝ))
    (walks : Fin m → FanWalk N)
    (hsame0 : ∀ k, (walks k).vert 0 = (walks ⟨0, hmpos⟩).vert 0)
    (hsame1 : ∀ k, (walks k).vert (Fin.last (walks k).nEdge) =
      (walks ⟨0, hmpos⟩).vert (Fin.last (walks ⟨0, hmpos⟩).nEdge))
    (hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      ∀ i : Fin ((walks k₁).nEdge + 1), (walks k₁).IsInternal i →
        ∀ j : Fin ((walks k₂).nEdge + 1), (walks k₂).IsInternal j →
          (walks k₁).vert i ≠ (walks k₂).vert j)
    (hpres : ∀ k : Fin m, ∀ i : Fin (walks k).nEdge,
      (N : ℝ) ^ (-alpha0) ≤ w ((walks k).vert i.castSucc) ((walks k).vert i.succ))
    (hexc : ∀ k : Fin m, ∃ i : Fin ((walks k).nEdge + 1), (walks k).IsInternal i ∧
      ∃ u : Fin N, u ≠ (walks k).vert i ∧ (N : ℝ) ^ beta0 < w ((walks k).vert i) u)
    (htree : FanExtendedTree w hw ((N : ℝ) ^ (2 : ℝ))) : m ≤ m0 - 1 := by
  by_contra hgt
  have hm : m0 ≤ m := by
    have hm0 : 1 ≤ m0 := one_le_m0
    omega
  let emb : Fin m0 → Fin m := fun k => ⟨k.1, by
    have hk := k.isLt
    omega⟩
  have hem0 : emb 0 = ⟨0, hmpos⟩ := Fin.ext (by simp [emb])
  let walks' : Fin m0 → FanWalk N := fun k => walks (emb k)
  refine fan_exceptional_family_false w hw hN walks' ?_ ?_ ?_ ?_ ?_ htree
  · intro k
    show (walks (emb k)).vert 0 = (walks (emb 0)).vert 0
    rw [hem0]
    exact hsame0 (emb k)
  · intro k
    show (walks (emb k)).vert (Fin.last (walks (emb k)).nEdge) =
      (walks (emb 0)).vert (Fin.last (walks (emb 0)).nEdge)
    rw [hem0]
    exact hsame1 (emb k)
  · intro k₁ k₂ hne i hi j hj
    exact hdisj (emb k₁) (emb k₂) (by
      intro h
      apply hne
      exact Fin.ext (by simpa [emb] using congrArg Fin.val h)) i hi j hj
  · intro k i
    simpa [walks'] using hpres (emb k) i
  · intro k
    simpa [walks'] using hexc (emb k)

end Section2
end CoulombR3

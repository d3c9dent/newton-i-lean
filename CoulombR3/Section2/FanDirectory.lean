import CoulombR3.Section2.FanPhysical

/-!
# Uniform deterministic endpoint directories for `p:fan`

The positive grid prefixes use the joint test-group net. At zero, the initial
phase coordinates alone determine a finite box code. Representatives in both
cases are actual test groups, and endpoint pairs retain their interaction class.
-/

open Set
open scoped BigOperators Classical

namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 900000 in
private theorem fan_zero_net {k : ℕ} (B : VlasovBackground) {N b : ℝ}
    (hN : 1 ≤ N) (hb₀ : N⁻¹ ≤ b) :
    ∃ (M : ℕ) (reps : Fin M → TestGroup k),
      (M : ℝ) ≤ ((2 * B.C0 + 3) * N) ^ (6 * k) ∧
      (∀ r, IsNetGroup B.E B.L0 B.C0 B.Emax b N 0 (reps r).cls (reps r) ∧
        (reps r).cls = (fun _ => 0)) ∧
      ∀ TG, IsNetGroup B.E B.L0 B.C0 B.Emax b N 0 TG.cls TG → TG.cls = (fun _ => 0) →
        ∃ r, (∀ i, ‖TG.x i 0 - (reps r).x i 0‖ ≤ 3 * b) ∧
          (∀ i, ‖TG.v i 0 - (reps r).v i 0‖ ≤ 3 * b) := by
  classical
  have hNpos : 0 < N := by linarith
  have hb : 0 < b := lt_of_lt_of_le (inv_pos.mpr hNpos) hb₀
  obtain ⟨T, hTcard, hTcov⟩ := exists_boxCell_finset (D := B.C0) hb (by linarith [B.hC0])
    (fun _ : Fin k × Fin 3 => (0 : ℝ))
  let Good := fun TG : TestGroup k =>
    IsNetGroup B.E B.L0 B.C0 B.Emax b N 0 TG.cls TG ∧ TG.cls = (fun _ => 0)
  let code := fun TG : TestGroup k => (posGrid b (fun i => TG.x i 0), velGrid b (fun i => TG.v i 0))
  let codes := (T ×ˢ T).filter (fun c => ∃ TG, Good TG ∧ code TG = c)
  let pick : codes → TestGroup k := fun c => Classical.choose (Finset.mem_filter.mp c.2).2
  have hpick (c : codes) : Good (pick c) ∧ code (pick c) = c.1 :=
    Classical.choose_spec (Finset.mem_filter.mp c.2).2
  let e : codes ≃ Fin codes.card := codes.equivFin
  refine ⟨codes.card, fun r => pick (e.symm r), ?_, fun r => (hpick (e.symm r)).1, ?_⟩
  · have hTcard' : (T.card : ℝ) ≤ ((2 * B.C0 + 3) * N) ^ (3 * k) := by
      have hn : ((⌊2 * B.C0 / b⌋₊ + 3 : ℕ) : ℝ) ≤ (2 * B.C0 + 3) * N := by
        have hC : 0 ≤ B.C0 := by linarith [B.hC0]
        have hbN : 1 / b ≤ N := by
          simpa only [one_div, inv_inv] using inv_anti₀ (inv_pos.mpr hNpos) hb₀
        have hscale : 2 * B.C0 / b ≤ 2 * B.C0 * N := by
          rw [show 2 * B.C0 / b = (2 * B.C0) * (1 / b) by ring]
          exact mul_le_mul_of_nonneg_left hbN (by positivity)
        push_cast
        linarith [Nat.floor_le (show 0 ≤ 2 * B.C0 / b by positivity)]
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((⌊2 * B.C0 / b⌋₊ + 3 : ℕ) : ℝ))
        hn (Fintype.card (Fin k × Fin 3))
      have hcast : (T.card : ℝ) ≤ (((⌊2 * B.C0 / b⌋₊ + 3 : ℕ) : ℝ)) ^
          Fintype.card (Fin k × Fin 3) := by exact_mod_cast hTcard
      simpa [Fintype.card_prod, Nat.mul_comm] using hcast.trans h
    have hcodes : codes.card ≤ T.card * T.card := by
      simpa [codes, Finset.card_product] using Finset.card_filter_le (T ×ˢ T)
        (fun c => ∃ TG, Good TG ∧ code TG = c)
    have hmul := mul_le_mul hTcard' hTcard' (by positivity)
      (pow_nonneg (by nlinarith [B.hC0]) _)
    exact (by exact_mod_cast hcodes : (codes.card : ℝ) ≤ (T.card : ℝ) * T.card).trans
      (by simpa only [← pow_add, show 3 * k + 3 * k = 6 * k by omega] using hmul)
  · intro TG hTG hcls
    have hC : TG.C₀ = B.C0 := hTG.2.2.2.1
    have hx (i : Fin k) : ‖TG.x i 0‖ ≤ B.C0 := by
      have h := TG.hinit_xv i
      rw [hC] at h
      linarith [norm_nonneg (TG.v i 0)]
    have hv (i : Fin k) : ‖TG.v i 0‖ ≤ B.C0 := by
      have h := TG.hinit_xv i
      rw [hC] at h
      linarith [norm_nonneg (TG.x i 0)]
    have hcod : code TG ∈ codes := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ⟨TG, ⟨hTG, hcls⟩, rfl⟩⟩
      · exact hTcov _ fun q => by simpa using (abs_coord_le_norm (TG.x q.1 0) q.2).trans (hx q.1)
      · exact hTcov _ fun q => by simpa using (abs_coord_le_norm (TG.v q.1 0) q.2).trans (hv q.1)
    let c : codes := ⟨code TG, hcod⟩
    have hec : e.symm (e c) = c := e.symm_apply_apply c
    have hcodesEq : code TG = code (pick c) := (hpick c).2.symm
    refine ⟨e c, ?_, ?_⟩
    · intro i
      dsimp only
      rw [hec]
      have hpos : posGrid b (fun l => TG.x l 0) = posGrid b (fun l => (pick c).x l 0) :=
        congrArg Prod.fst hcodesEq
      exact norm_sub_le_of_posGrid_eq hb hpos i
    · intro i
      dsimp only
      rw [hec]
      have hvel : velGrid b (fun l => TG.v l 0) = velGrid b (fun l => (pick c).v l 0) :=
        congrArg Prod.snd hcodesEq
      exact norm_sub_le_of_velGrid_eq hb hvel i


/-- A deterministic pair of endpoints from a single interaction class. -/
structure FanEndpointPair where
  size : ℕ
  time : ℝ
  group : TestGroup size
  left : Fin size
  right : Fin size
  sameClass : group.cls left = group.cls right

namespace FanEndpointPair

/-- The left representative's phase on the prefix. -/
def leftPhase (e : FanEndpointPair) (t : ℝ) : PhasePoint :=
  (e.group.x e.left t, e.group.v e.left t)

/-- The right representative's phase on the prefix. -/
def rightPhase (e : FanEndpointPair) (t : ℝ) : PhasePoint :=
  (e.group.x e.right t, e.group.v e.right t)

/-- A length-two replacement is allowed only for distinct endpoints. -/
def valid (e : FanEndpointPair) {N : ℕ} (a : FanCandidate N) : Prop :=
  e.left ≠ e.right ∨ 3 ≤ a.walk.nEdge

end FanEndpointPair

set_option maxHeartbeats 1500000 in
/-- The range of the directory covers the rounded observation time of every
prefix. The two endpoints are approximated using the same representative. -/
theorem fan_uniform_endpoint_directory (B : VlasovBackground) (kmax : ℕ) :
    ∃ (C : ℝ) (C4 N0 : ℕ), 3 ≤ C ∧ 3 ≤ N0 ∧ ∀ N ≥ N0,
      ∃ (M : ℕ) (entry : Fin M → FanEndpointPair),
        M ≤ N ^ C4 ∧
        (∀ r, (entry r).size ≤ kmax ∧ (entry r).time ∈ Icc 0 B.T ∧
          IsNetGroup B.E B.L0 B.C0 B.Emax (fanInner N) N
            (entry r).time (entry r).group.cls (entry r).group) ∧
        ∀ (j : Fin (⌊(N : ℝ) ^ (20 : ℕ)⌋₊ + 1)), timeGridPoint N j.1 ≤ B.T →
          ∀ (k : ℕ), k ≤ kmax → ∀ (TG : TestGroup k),
            IsNetGroup B.E B.L0 B.C0 B.Emax (fanInner N) N (timeGridPoint N j.1) TG.cls TG →
            TG.cls = (fun _ => 0) → ∀ a d : Fin k,
              ∃ r : Fin M, (entry r).time = timeGridPoint N j.1 ∧
                ((entry r).left = (entry r).right ↔ a = d) ∧
                ∀ t ∈ Icc 0 (timeGridPoint N j.1),
                  ‖TG.x a t - (entry r).group.x (entry r).left t‖ ≤ C * fanInner N ∧
                  ‖TG.x d t - (entry r).group.x (entry r).right t‖ ≤ C * fanInner N ∧
                  ‖TG.v a t - (entry r).group.v (entry r).left t‖ ≤ C * fanInner N ∧
                  ‖TG.v d t - (entry r).group.v (entry r).right t‖ ≤ C * fanInner N := by
  classical
  obtain ⟨D, C2, hD, _hC2, hnet⟩ := lemma_1_5_net (k_star := kmax)
    B.E B.L0 B.C0 B.Emax B.hL0 (by linarith [B.hC0]) B.hEmax
    B.hE_bound_global B.hE_lip_global
  let C := max 3 D
  let exponent := max ⌈C2⌉₊ (6 * kmax + 1)
  let A := 2 * B.C0 + 3
  let N0 := max 3 (max ((kmax + 1) ^ 3) ⌈A ^ (6 * kmax)⌉₊)
  refine ⟨C, 22 + exponent, N0, le_max_left .., le_max_left .., ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := (le_max_left .. : 3 ≤ N0).trans hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hb0 : (N : ℝ)⁻¹ ≤ fanInner N := by
    rw [← Real.rpow_neg_one, fanInner]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num [gamma0]
  have hb1 : fanInner N ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num [gamma0]
  have hb : 0 ≤ fanInner N := (fanInner_pos (by linarith)).le
  let Grid := {j : Fin (⌊(N : ℝ) ^ (20 : ℕ)⌋₊ + 1) // timeGridPoint N j.1 ≤ B.T}
  let Index := Grid × Fin (kmax + 1)
  let τ : Index → ℝ := fun p => timeGridPoint N p.1.1.1
  have hτ (p : Index) : τ p ∈ Icc 0 B.T := ⟨by
    dsimp [τ, timeGridPoint, timeGridStep]; positivity, p.1.2⟩
  let Good (p : Index) (TG : TestGroup p.2.1) :=
    IsNetGroup B.E B.L0 B.C0 B.Emax (fanInner N) N (τ p) TG.cls TG
  have hfamily (p : Index) :
      ∃ (m : ℕ) (reps : Fin m → TestGroup p.2.1), m ≤ N ^ exponent ∧
        (∀ r, Good p (reps r)) ∧
        ∀ TG, Good p TG → TG.cls = (fun _ => 0) →
          ∃ r, (∀ a d, (reps r).cls a = (reps r).cls d) ∧
            (∀ i t, t ∈ Icc 0 (τ p) → ‖TG.x i t - (reps r).x i t‖ ≤ C * fanInner N) ∧
            (∀ i t, t ∈ Icc 0 (τ p) → ‖TG.v i t - (reps r).v i t‖ ≤ C * fanInner N) := by
    have hk : p.2.1 ≤ kmax := Nat.le_of_lt_succ p.2.2
    rcases (hτ p).1.eq_or_lt with ht | ht
    · have ht : τ p = 0 := ht.symm
      obtain ⟨m, reps, hcard, hrep, hcover⟩ := fan_zero_net (k := p.2.1) B hN1 hb0
      have hA : 1 ≤ A := by dsimp [A]; linarith [B.hC0]
      have hAN : A ^ (6 * kmax) ≤ N := (Nat.le_ceil _).trans (by
        exact_mod_cast (show ⌈A ^ (6 * kmax)⌉₊ ≤ N from
          (le_max_right ..).trans ((le_max_right .. : _ ≤ N0).trans hN)))
      have hsize : (m : ℝ) ≤ (N : ℝ) ^ exponent := calc
        (m : ℝ) ≤ (A * N) ^ (6 * p.2.1) := hcard
        _ = A ^ (6 * p.2.1) * (N : ℝ) ^ (6 * p.2.1) := mul_pow ..
        _ ≤ (N : ℝ) * (N : ℝ) ^ (6 * kmax) := mul_le_mul
          ((pow_le_pow_right₀ hA (by omega)).trans hAN)
          (pow_le_pow_right₀ hN1 (by omega)) (by positivity) (by positivity)
        _ = (N : ℝ) ^ (6 * kmax + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (N : ℝ) ^ exponent := pow_le_pow_right₀ hN1 (le_max_right ..)
      refine ⟨m, reps, by exact_mod_cast hsize, ?_, ?_⟩
      · intro r
        simpa only [Good, ht] using (hrep r).1
      · intro TG hTG hcls
        obtain ⟨r, hx, hv⟩ := hcover TG (by simpa only [Good, ht] using hTG) hcls
        have hC : 3 * fanInner N ≤ C * fanInner N :=
          mul_le_mul_of_nonneg_right (le_max_left ..) hb
        refine ⟨r, fun a d => by rw [(hrep r).2], ?_, ?_⟩
        · intro i t hmem
          obtain rfl : t = 0 := le_antisymm (hmem.2.trans_eq ht) hmem.1
          exact (hx i).trans hC
        · intro i t hmem
          obtain rfl : t = 0 := le_antisymm (hmem.2.trans_eq ht) hmem.1
          exact (hv i).trans hC
    · obtain ⟨m, reps, hcard, hrep, hcover⟩ :=
        hnet _ hk N (τ p) (fanInner N) (by exact_mod_cast hN3) ht ((hτ p).2.trans B.hT_le_one) hb0 hb1
      have hsize : (m : ℝ) ≤ (N : ℝ) ^ exponent := by
        rw [← Real.rpow_natCast]
        exact hcard.trans (Real.rpow_le_rpow_of_exponent_le hN1
          ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left .. : ⌈C2⌉₊ ≤ exponent))))
      refine ⟨m, reps, by exact_mod_cast hsize, hrep, ?_⟩
      intro TG hTG hcls
      obtain ⟨r, hc, hx, hv⟩ := hcover TG.cls TG hTG
      have hC : D * fanInner N ≤ C * fanInner N :=
        mul_le_mul_of_nonneg_right (le_max_right ..) hb
      exact ⟨r, fun a d => (hc a d).2 (by rw [hcls]),
        fun i t ht => (hx i t ht).trans hC, fun i t ht => (hv i t ht).trans hC⟩
  choose m reps hcard hrep hcover using hfamily
  let Pair (p : Index) (r : Fin (m p)) :=
    {ad : Fin p.2.1 × Fin p.2.1 // (reps p r).cls ad.1 = (reps p r).cls ad.2}
  let Catalog := Σ p : Index, Σ r : Fin (m p), Pair p r
  let M := Fintype.card Catalog
  let e := Fintype.equivFin Catalog
  let point (z : Catalog) : FanEndpointPair :=
    ⟨z.1.2.1, τ z.1, reps z.1 z.2.1, z.2.2.1.1, z.2.2.1.2, z.2.2.2⟩
  refine ⟨M, point ∘ e.symm, ?_, fun r => ⟨Nat.le_of_lt_succ (e.symm r).1.2.2, hτ (e.symm r).1, hrep _ _⟩, ?_⟩
  · have hGrid : Fintype.card Grid ≤ N ^ 21 := by
      have hsub := Fintype.card_subtype_le (fun j : Fin (⌊(N : ℝ) ^ (20 : ℕ)⌋₊ + 1) =>
        timeGridPoint N j.1 ≤ B.T)
      rw [Fintype.card_fin] at hsub
      have hf : ⌊(N : ℝ) ^ (20 : ℕ)⌋₊ = N ^ 20 := by
        rw [← Nat.cast_pow, Nat.floor_natCast]
      conv at hsub => rhs; rw [hf]
      have heq : Fintype.card Grid = Fintype.card
          {j : Fin (⌊(N : ℝ) ^ (20 : ℕ)⌋₊ + 1) // timeGridPoint N j.1 ≤ B.T} :=
        Fintype.card_congr (Equiv.refl Grid)
      rw [heq]
      apply hsub.trans
      calc N ^ 20 + 1 ≤ N ^ 20 + N ^ 20 :=
          Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
        _ = N ^ 20 * 2 := by ring
        _ ≤ N ^ 21 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have hpair (p : Index) (r : Fin (m p)) :
        Fintype.card (Pair p r) ≤ (kmax + 1) ^ 2 := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_prod, Fintype.card_fin, pow_two]
      exact Nat.mul_le_mul (Nat.le_of_lt p.2.2) (Nat.le_of_lt p.2.2)
    have hlocal (p : Index) :
        Fintype.card (Σ r : Fin (m p), Pair p r) ≤ N ^ exponent * (kmax + 1) ^ 2 := by
      rw [Fintype.card_sigma]
      calc
        _ ≤ ∑ _ : Fin (m p), (kmax + 1) ^ 2 := Finset.sum_le_sum fun r _ => hpair p r
        _ = m p * (kmax + 1) ^ 2 := by simp
        _ ≤ N ^ exponent * (kmax + 1) ^ 2 := Nat.mul_le_mul_right _ (hcard p)
    have hI : Fintype.card Index ≤ N ^ 21 * (kmax + 1) := by
      dsimp [Index]
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hGrid
    have hkN : (kmax + 1) ^ 3 ≤ N :=
      (le_max_left ..).trans ((le_max_right .. : _ ≤ N0).trans hN)
    dsimp only [M, Catalog]
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Index, N ^ exponent * (kmax + 1) ^ 2 :=
        Finset.sum_le_sum fun p _ => hlocal p
      _ = Fintype.card Index * (N ^ exponent * (kmax + 1) ^ 2) := by simp
      _ ≤ (N ^ 21 * (kmax + 1)) * (N ^ exponent * (kmax + 1) ^ 2) :=
        Nat.mul_le_mul_right _ hI
      _ = (N ^ 21 * N ^ exponent) * (kmax + 1) ^ 3 := by ring
      _ ≤ (N ^ 21 * N ^ exponent) * N := Nat.mul_le_mul_left _ hkN
      _ = N ^ (22 + exponent) := by rw [← pow_add, ← pow_succ]; congr 1; omega
  · intro j hj k hk TG hTG hcls a d
    let p : Index := (⟨j, hj⟩, ⟨k, Nat.lt_succ_of_le hk⟩)
    obtain ⟨r, hclass, hx, hv⟩ := hcover p TG hTG hcls
    let z : Catalog := ⟨p, r, ⟨(a, d), hclass a d⟩⟩
    refine ⟨e z, ?_⟩
    have hez : e.symm (e z) = z := e.symm_apply_apply z
    have hpoint : (point ∘ e.symm) (e z) = point z := congrArg point hez
    rw [hpoint]
    exact ⟨rfl, Iff.rfl, fun t ht => ⟨hx a t ht, hx d t ht, hv a t ht, hv d t ht⟩⟩


/-- The deterministic directory applies to the two actual endpoint components
on the rounded prefix, keeping the equality of the physical endpoints. -/
theorem fan_physical_endpoints_in_catalog
    {N kmax M : ℕ} {B : VlasovBackground} {P : GroupSystem N}
    {G : SimpleGraph (Fin N)} {s C : ℝ}
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 B.T) (hPN : P.N = N)
    (entry : Fin M → FanEndpointPair)
    (hcover : ∀ (j : Fin (⌊(N : ℝ) ^ (20 : ℕ)⌋₊ + 1)), timeGridPoint N j.1 ≤ B.T →
      ∀ (k : ℕ), k ≤ kmax → ∀ (TG : TestGroup k),
        IsNetGroup B.E B.L0 B.C0 B.Emax (fanInner N) N (timeGridPoint N j.1) TG.cls TG →
        TG.cls = (fun _ => 0) → ∀ a d : Fin k,
          ∃ r : Fin M, (entry r).time = timeGridPoint N j.1 ∧
            ((entry r).left = (entry r).right ↔ a = d) ∧
            ∀ t ∈ Icc 0 (timeGridPoint N j.1),
              ‖TG.x a t - (entry r).group.x (entry r).left t‖ ≤ C * fanInner N ∧
              ‖TG.x d t - (entry r).group.x (entry r).right t‖ ≤ C * fanInner N ∧
              ‖TG.v a t - (entry r).group.v (entry r).left t‖ ≤ C * fanInner N ∧
              ‖TG.v d t - (entry r).group.v (entry r).right t‖ ≤ C * fanInner N)
    (hgroups : ∀ σ ∈ Icc 0 s, ∀ U, IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P σ kmax U)
    (hrem : ∀ i j l : Fin N, l ∈ bulkStrongComponent G i ∪ bulkStrongComponent G j →
      ∀ t ∈ Icc 0 s,
        ‖bulkRemainderIntegral B P l ((bulkStrongComponent G i ∪ bulkStrongComponent G j).erase l) t‖
          ≤ fanInner N)
    (i j : Fin N) :
    ∃ r : Fin M, (entry r).time ∈ Icc 0 s ∧ s - (entry r).time < timeGridStep N ∧
      ((entry r).left = (entry r).right ↔ i = j) ∧
      ∀ t ∈ Icc 0 (entry r).time,
        ‖((entry r).leftPhase t).1 - P.x i t‖ ≤ C * fanInner N ∧
        ‖((entry r).leftPhase t).2 - P.v i t‖ ≤ C * fanInner N ∧
        ‖((entry r).rightPhase t).1 - P.x j t‖ ≤ C * fanInner N ∧
        ‖((entry r).rightPhase t).2 - P.v j t‖ ≤ C * fanInner N := by
  obtain ⟨q, hσ, hgap⟩ := fan_grid_time_below hN ⟨hs.1, hs.2.trans B.hT_le_one⟩
  let σ := timeGridPoint N q.1
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G j
  obtain ⟨k, e, TG, he, hk, hmem, ht0, ht1, hN', hL, hC, hE, hG, hcls, hx, hv, hg, hF⟩ :=
    hgroups σ hσ U ⟨i, j, rfl⟩
  obtain ⟨a, ha⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
  obtain ⟨d, hd⟩ := (hmem j).mp (Finset.mem_union_right _ (self_mem_bulkStrongComponent G j))
  have hTG : IsNetGroup B.E B.L0 B.C0 B.Emax (fanInner N) N σ TG.cls TG := by
    refine ⟨hN'.trans hPN, ht1, hL, hC, hE, hG, rfl, hF, ?_⟩
    intro l t ht
    have ht' : t ∈ Icc 0 σ := by simpa only [GroupSystem.J, ht0, ht1] using ht
    rw [hg l t ht']
    exact hrem i j (e l) ((hmem (e l)).mpr ⟨l, rfl⟩) t
      (Icc_subset_Icc le_rfl hσ.2 ht')
  obtain ⟨r, htime, hsame, hphase⟩ := hcover q (hσ.2.trans hs.2) k hk TG hTG hcls a d
  refine ⟨r, htime ▸ hσ, htime ▸ hgap, hsame.trans ?_, ?_⟩
  · rw [← ha, ← hd]
    exact he.eq_iff.symm
  · intro t ht
    rw [htime] at ht
    obtain ⟨hxa, hxd, hva, hvd⟩ := hphase t ht
    rw [hx a t ht, ha, norm_sub_rev] at hxa
    rw [hx d t ht, hd, norm_sub_rev] at hxd
    rw [hv a t ht, ha, norm_sub_rev] at hva
    rw [hv d t ht, hd, norm_sub_rev] at hvd
    exact ⟨hxa, hva, hxd, hvd⟩

end CoulombR3.Section2

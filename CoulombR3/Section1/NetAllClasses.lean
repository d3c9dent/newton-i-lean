import CoulombR3.Section1.GroupRelabel

/-!
# A uniform net over all interaction-class partitions

`net_cover_strong` in `Net.lean` gives, for each fixed class function `cls : Fin k → ℕ`,
a family of test groups covering every test group with that class function.  To obtain a
uniform net over all probes it remains to take the union of these families over all class
functions.

Because only the equality pattern of `cls` matters, it suffices to consider classes of the
form `fun i => (f i : ℕ)` for `f : Fin k → Fin k`.  This is a finite index set (of cardinality
`k^k`).  The theorem below applies `net_cover_strong` to each `f`, takes the disjoint union
of the resulting representative families, and absorbs the finite factor `k^k` into the
constant `Cexp` in the exponential.

A target test group with arbitrary class function `cls` is first replaced, using
`TestGroup.canonicalize` from `GroupRelabel.lean`, by one whose class function is the
canonical `Fin k`-valued representative selected by `canonicalClsFun cls`.  Its dynamics are
unchanged, so an approximation of the canonicalized group is an approximation of the
original one, and the representative has the same class partition as the target.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-- `IsNetGroup` is a conjunction; this projection extracts its class-function field. -/
lemma IsNetGroup.cls_eq {k : ℕ} {E : ℝ → R3 → R3} {L₀ C₀ Emax b N s : ℝ}
    {cls : Fin k → ℕ} {TG : TestGroup k}
    (h : IsNetGroup E L₀ C₀ Emax b N s cls TG) :
    TG.cls = cls :=
  h.2.2.2.2.2.2.1

/-- **Uniform net over all class partitions**, fixed group size `k`.

For every level-set class of test groups on `[0, s]` with perturbation bound `b`, the union
of the class-by-class nets of `net_cover_strong` over all class functions `Fin k → ℕ`
contains at most `exp (Cexp * (log N + δ⁻¹))` representatives.  The constants `C` and
`Cexp` depend only on `k` and the field data `E, L₀, C₀, Emax`; in particular they are
independent of the class partition, `N`, `s`, `b`, and `δ`. -/
theorem net_cover_all_classes {k : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax)
    (hE_bound : ∀ t x, ‖E t x‖ ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) :
    ∃ C Cexp : ℝ, 0 < C ∧ 0 < Cexp ∧
      ∀ (N s b : ℝ), 3 ≤ N → 0 < s → s ≤ 1 →
        N⁻¹ ≤ b → b ≤ N ^ (-(1 / 3 : ℝ)) →
        ∀ δ : ℝ, N⁻¹ ≤ δ → δ ≤ 1 →
          ∃ (M : ℕ) (reps : Fin M → TestGroup k),
            (M : ℝ) ≤ Real.exp (Cexp * (Real.log N + δ⁻¹)) ∧
            (∀ r, IsNetGroup E L₀ C₀ Emax b N s (reps r).cls (reps r)) ∧
            ∀ (cls : Fin k → ℕ) (TG : TestGroup k),
              IsNetGroup E L₀ C₀ Emax b N s cls TG →
              ∃ r : Fin M,
                (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧
                (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ C * δ * b) ∧
                (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ C * b) := by
  classical
  obtain ⟨C, Cexp, hC, hCexp, hstrong⟩ :=
    net_cover_strong (k := k) E L₀ C₀ Emax hL₀ hC₀ hEmax hE_bound hE_lip
  -- The finite number of class functions `Fin k → Fin k`.
  let K : ℝ := (Fintype.card (Fin k → Fin k) : ℝ)
  have hKnonneg : 0 ≤ K := by positivity
  refine ⟨C, Cexp + K, hC, add_pos_of_pos_of_nonneg hCexp hKnonneg, ?_⟩
  intro N s b hN3 hs hs1 hb1 hb2 δ hδ1 hδ2
  let x : ℝ := Real.log N + δ⁻¹
  -- For each `f : Fin k → Fin k`, use the class function `fun i => (f i : ℕ)`.
  have hdata : ∀ f : Fin k → Fin k,
      ∃ (M : ℕ) (reps : Fin M → TestGroup k),
        (M : ℝ) ≤ Real.exp (Cexp * x) ∧
        (∀ r, IsNetGroup E L₀ C₀ Emax b N s (fun i => (f i : ℕ)) (reps r)) ∧
        (∀ TG, IsNetGroup E L₀ C₀ Emax b N s (fun i => (f i : ℕ)) TG →
          ∃ r : Fin M,
            (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ C * δ * b) ∧
            (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ C * b)) := by
    intro f
    exact hstrong (fun i => (f i : ℕ)) N s b hN3 hs hs1 hb1 hb2 δ hδ1 hδ2
  choose Mf repf hPf using hdata
  have hMf_bound : ∀ f : Fin k → Fin k, (Mf f : ℝ) ≤ Real.exp (Cexp * x) :=
    fun f => (hPf f).1
  have hMf_net : ∀ (f : Fin k → Fin k) (r : Fin (Mf f)),
      IsNetGroup E L₀ C₀ Emax b N s (fun i => (f i : ℕ)) (repf f r) :=
    fun f r => (hPf f).2.1 r
  have hMf_cover : ∀ (f : Fin k → Fin k) (TG : TestGroup k),
      IsNetGroup E L₀ C₀ Emax b N s (fun i => (f i : ℕ)) TG →
      ∃ r : Fin (Mf f),
        (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (repf f r).x i t‖ ≤ C * δ * b) ∧
        (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (repf f r).v i t‖ ≤ C * b) :=
    fun f TG h => (hPf f).2.2 TG h
  -- The disjoint union of the class-by-class nets.
  let α := Σ f : Fin k → Fin k, Fin (Mf f)
  let M : ℕ := Fintype.card α
  let e : α ≃ Fin M := Fintype.equivFin α
  let reps : Fin M → TestGroup k := fun r =>
    let a : α := e.symm r
    repf a.1 a.2
  refine ⟨M, reps, ?_, ?_, ?_⟩
  · -- Bound the total number of representatives.
    have hM_eq : (M : ℝ) = ∑ f : Fin k → Fin k, (Mf f : ℝ) := by
      simp [M, α, Fintype.card_sigma]
    have hsum : (M : ℝ) ≤ ∑ f : Fin k → Fin k, Real.exp (Cexp * x) := by
      rw [hM_eq]
      exact Finset.sum_le_sum (fun f _ => hMf_bound f)
    have hcard : (∑ f : Fin k → Fin k, Real.exp (Cexp * x)) =
        K * Real.exp (Cexp * x) := by
      simp [K, Finset.sum_const, nsmul_eq_mul]
    have hx1 : 1 ≤ x := by
      have hNpos : 0 < N := by linarith
      have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
      have hδpos : 0 < δ := lt_of_lt_of_le (inv_pos.mpr hNpos) hδ1
      have hinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδpos).mpr hδ2
      simp only [x]
      linarith
    have hKle : K ≤ Real.exp K := by
      linarith [Real.add_one_le_exp K]
    have hKx : K ≤ K * x := by
      simpa using mul_le_mul_of_nonneg_left hx1 hKnonneg
    have hKexp : K ≤ Real.exp (K * x) :=
      hKle.trans (Real.exp_le_exp.mpr hKx)
    calc (M : ℝ) ≤ ∑ f : Fin k → Fin k, Real.exp (Cexp * x) := hsum
      _ = K * Real.exp (Cexp * x) := hcard
      _ ≤ Real.exp (K * x) * Real.exp (Cexp * x) := by gcongr
      _ = Real.exp ((Cexp + K) * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ = Real.exp ((Cexp + K) * (Real.log N + δ⁻¹)) := rfl
  · -- Every representative belongs to the corresponding level-set class.
    intro r
    let a : α := e.symm r
    have hreps : reps r = repf a.1 a.2 := rfl
    rw [hreps]
    have hnet := hMf_net a.1 a.2
    have hcls : (repf a.1 a.2).cls = (fun i => (a.1 i : ℕ)) :=
      IsNetGroup.cls_eq hnet
    rw [hcls]
    exact hnet
  · -- Cover every target test group with an arbitrary class function.
    intro cls TG hTG
    let f : Fin k → Fin k := canonicalClsFun TG.cls
    -- Replace `TG` by its canonical representative.
    have hcan : IsNetGroup E L₀ C₀ Emax b N s (fun i => (f i : ℕ)) TG.canonicalize := by
      have h := IsNetGroup.relabel (cls' := fun i => (f i : ℕ))
        (hcls := fun i j => canonicalClsFun_coe_eq_iff TG.cls i j) hTG
      simpa [TestGroup.canonicalize, f] using h
    obtain ⟨j, hjx, hjv⟩ := hMf_cover f TG.canonicalize hcan
    let r : Fin M := e ⟨f, j⟩
    have he : e.symm r = ⟨f, j⟩ := by
      simp [r]
    have hreps : reps r = repf f j := by
      change repf (e.symm r).1 (e.symm r).2 = repf f j
      rw [he]
    have hrepcls : (repf f j).cls = (fun i => (f i : ℕ)) :=
      IsNetGroup.cls_eq (hMf_net f j)
    refine ⟨r, ?_, ?_, ?_⟩
    · intro i l
      rw [hreps, hrepcls]
      exact canonicalClsFun_coe_eq_iff TG.cls i l
    · rw [hreps]
      simpa using hjx
    · rw [hreps]
      simpa using hjv


/-- **Uniform net over all class partitions and all group sizes `k ≤ k_star`.**

The constants `C` and `Cexp` depend only on the maximal size `k_star` and the field data
`E, L₀, C₀, Emax`; they are independent of `k`, of the class partition, and of `N, s, b, δ`.
The price for uniformity in `k` is that the constants may grow with `k_star`. -/
theorem net_cover_all_classes_le {k_star : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax)
    (hE_bound : ∀ t x, ‖E t x‖ ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) :
    ∃ C Cexp : ℝ, 0 < C ∧ 0 < Cexp ∧
      ∀ (k : ℕ), k ≤ k_star →
        ∀ (N s b : ℝ), 3 ≤ N → 0 < s → s ≤ 1 →
          N⁻¹ ≤ b → b ≤ N ^ (-(1 / 3 : ℝ)) →
          ∀ δ : ℝ, N⁻¹ ≤ δ → δ ≤ 1 →
            ∃ (M : ℕ) (reps : Fin M → TestGroup k),
              (M : ℝ) ≤ Real.exp (Cexp * (Real.log N + δ⁻¹)) ∧
              (∀ r, IsNetGroup E L₀ C₀ Emax b N s (reps r).cls (reps r)) ∧
              ∀ (cls : Fin k → ℕ) (TG : TestGroup k),
                IsNetGroup E L₀ C₀ Emax b N s cls TG →
                ∃ r : Fin M,
                  (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ C * δ * b) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ C * b) := by
  classical
  -- Choose the per-size constants, then dominate them by a single finite sum.
  have hconst : ∀ k : Fin (k_star + 1),
      ∃ C Cexp : ℝ, 0 < C ∧ 0 < Cexp ∧
        ∀ (N s b : ℝ), 3 ≤ N → 0 < s → s ≤ 1 →
          N⁻¹ ≤ b → b ≤ N ^ (-(1 / 3 : ℝ)) →
          ∀ δ : ℝ, N⁻¹ ≤ δ → δ ≤ 1 →
            ∃ (M : ℕ) (reps : Fin M → TestGroup k),
              (M : ℝ) ≤ Real.exp (Cexp * (Real.log N + δ⁻¹)) ∧
              (∀ r, IsNetGroup E L₀ C₀ Emax b N s (reps r).cls (reps r)) ∧
              ∀ (cls : Fin k → ℕ) (TG : TestGroup k),
                IsNetGroup E L₀ C₀ Emax b N s cls TG →
                ∃ r : Fin M,
                  (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ C * δ * b) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ C * b) := by
    intro k
    exact net_cover_all_classes (k := k.val) E L₀ C₀ Emax hL₀ hC₀ hEmax hE_bound hE_lip
  let Ck : Fin (k_star + 1) → ℝ := fun k => Classical.choose (hconst k)
  let Cexpk : Fin (k_star + 1) → ℝ := fun k =>
    Classical.choose (Classical.choose_spec (hconst k))
  have hspec : ∀ k : Fin (k_star + 1),
      0 < Ck k ∧ 0 < Cexpk k ∧
        ∀ (N s b : ℝ), 3 ≤ N → 0 < s → s ≤ 1 →
          N⁻¹ ≤ b → b ≤ N ^ (-(1 / 3 : ℝ)) →
          ∀ δ : ℝ, N⁻¹ ≤ δ → δ ≤ 1 →
            ∃ (M : ℕ) (reps : Fin M → TestGroup k.val),
              (M : ℝ) ≤ Real.exp (Cexpk k * (Real.log N + δ⁻¹)) ∧
              (∀ r, IsNetGroup E L₀ C₀ Emax b N s (reps r).cls (reps r)) ∧
              ∀ (cls : Fin k.val → ℕ) (TG : TestGroup k.val),
                IsNetGroup E L₀ C₀ Emax b N s cls TG →
                ∃ r : Fin M,
                  (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ Ck k * δ * b) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ Ck k * b) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hconst k))
  let Cmax : ℝ := ∑ k : Fin (k_star + 1), Ck k
  let Cexpmax : ℝ := ∑ k : Fin (k_star + 1), Cexpk k
  have hCmax_pos : 0 < Cmax := by
    dsimp [Cmax]
    exact Finset.sum_pos (fun k _ => (hspec k).1) Finset.univ_nonempty
  have hCexpmax_pos : 0 < Cexpmax := by
    dsimp [Cexpmax]
    exact Finset.sum_pos (fun k _ => (hspec k).2.1) Finset.univ_nonempty
  refine ⟨Cmax, Cexpmax, hCmax_pos, hCexpmax_pos, ?_⟩
  intro k hk N s b hN3 hs hs1 hb1 hb2 δ hδ1 hδ2
  let j : Fin (k_star + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  obtain ⟨M, reps, hbound, hnet, hcover⟩ :=
    (hspec j).2.2 N s b hN3 hs hs1 hb1 hb2 δ hδ1 hδ2
  have hC_le : Ck j ≤ Cmax := by
    dsimp [Cmax]
    exact Finset.single_le_sum (fun i _ => le_of_lt (hspec i).1) (Finset.mem_univ j)
  have hCexp_le : Cexpk j ≤ Cexpmax := by
    dsimp [Cexpmax]
    exact Finset.single_le_sum (fun i _ => le_of_lt (hspec i).2.1) (Finset.mem_univ j)
  have hNpos : 0 < N := by linarith
  have hδpos : 0 < δ := lt_of_lt_of_le (inv_pos.mpr hNpos) hδ1
  have hbpos : 0 < b := lt_of_lt_of_le (inv_pos.mpr hNpos) hb1
  have hx1 : 1 ≤ Real.log N + δ⁻¹ := by
    have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    have hinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδpos).mpr hδ2
    linarith
  have hx0 : 0 ≤ Real.log N + δ⁻¹ := by linarith
  have hbound' : (M : ℝ) ≤ Real.exp (Cexpmax * (Real.log N + δ⁻¹)) := by
    refine hbound.trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCexp_le hx0)
  refine ⟨M, reps, hbound', hnet, ?_⟩
  intro cls TG hTG
  obtain ⟨r, heq, hx, hv⟩ := hcover cls TG hTG
  refine ⟨r, heq, ?_, ?_⟩
  · intro i t ht
    have hδb : 0 ≤ δ * b := mul_nonneg hδpos.le hbpos.le
    have hle : Ck j * δ * b ≤ Cmax * δ * b := by
      calc Ck j * δ * b = Ck j * (δ * b) := by ring
        _ ≤ Cmax * (δ * b) := mul_le_mul_of_nonneg_right hC_le hδb
        _ = Cmax * δ * b := by ring
    exact (hx i t ht).trans hle
  · intro i t ht
    have hle : Ck j * b ≤ Cmax * b :=
      mul_le_mul_of_nonneg_right hC_le hbpos.le
    exact (hv i t ht).trans hle

end Section1
end CoulombR3

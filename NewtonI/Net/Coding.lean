import NewtonI.Net.Counting

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup IsNetGroup intervalB
  badDyadicInterval goodDyadicInterval good_dyadic_level_depth goodDyadicLeaves
  goodDyadicLeaves_props adaptiveTree adaptiveLeaves goodSubLeaves
  goodSubLeaves_root adaptiveLeaves_toFinset_eq_goodSubLeaves adaptiveLeaves_length_eq_goodDyadicLeaves adaptiveLeaves_eq_leafPositions
  adaptiveTree_leaves_eq_adaptiveLeaves_length treeToken leaf_record_stability tree_token_count
  net_cover_strong
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000


/-- The two dynamical inputs to the coding theorem. Only the second one
carries a loss depending on the binary scale. -/
structure Sparse {k : ℕ} (TG : TestGroup k) (J : ℕ) : Prop where
  density : ∀ (m j : ℕ), j < 2 ^ m →
    intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j)
      ≤ (1 + TG.L₀ + (k : ℝ)^2) * TG.N ^ 2
  levels : ∀ m : ℕ, (TG.t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + TG.L₀) ≤ 1 / 2 →
    (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).card ≤ J

/-- Adaptive coding for any realized subfamily of solutions. -/
theorem net_cover_strong {k : ℕ} (L₀ C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C Cexp : ℝ, 0 < C ∧ 0 < Cexp ∧
      ∀ E : ℝ → R3 → R3, (∀ t x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) →
      ∀ (cls : Fin k → Fin k → Bool) (N s b : ℝ), 3 ≤ N → 0 < s → s ≤ 1 →
        N⁻¹ ≤ b →
        ∀ δ : ℝ, N⁻¹ ≤ δ → δ ≤ 1 →

        ∀ (Cbad : ℕ) (P : TestGroup k → Prop),
          (∀ x, P x → IsNetGroup E L₀ C₀ Emax b N s cls x) →
          (∀ x, P x → Sparse x Cbad) →
          ∃ (M : ℕ) (reps : Fin M → TestGroup k),
            (M : ℝ) ≤ Real.exp (Cexp * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹)) ∧
            (∀ r, P (reps r)) ∧
            (∀ TG, P TG → ∃ r : Fin M,
              (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ C * δ * b) ∧
              (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ C * b)) := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro E hE_lip cls N s b hN3 hs hs1 hb_ge δ hδ1 hδ2 Cbad P hnet hsparse
    have hNpos : 0 < N := by linarith
    have hδpos : 0 < δ := lt_of_lt_of_le (inv_pos.mpr hNpos) hδ1
    have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδpos).mpr hδ2
    have hlogN : 1 ≤ Real.log N := one_le_log_of_three_le hN3
    have hpenalty : 0 ≤ (Cbad : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    by_cases hClass : ∃ TG : TestGroup 0, P TG
    · rcases hClass with ⟨TG0, hTG0⟩
      refine ⟨1, fun _ => TG0, ?_, ?_, ?_⟩
      · have hnonneg : 0 ≤ 1 * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹) := by nlinarith
        simpa using Real.one_le_exp hnonneg
      · intro r
        exact hTG0
      · intro TG hTG
        refine ⟨0, ?_, ?_⟩
        · intro i
          exact Fin.elim0 i
        · intro i
          exact Fin.elim0 i
    · refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
      · positivity
      · intro r
        exact Fin.elim0 r
      · intro TG hTG
        exact absurd ⟨TG, hTG⟩ hClass
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    let CB : ℝ := 1 + L₀ + (k : ℝ) ^ 2
    have hCB : 0 ≤ CB := by
      dsimp [CB]
      positivity
    let Ca : ℝ := max 1 CB
    have hCa_ge : max 1 CB ≤ Ca := le_rfl
    let Mstate : ℝ := C₀
    have hMstate : 0 ≤ Mstate := by
      exact hC₀.le
    let A0 : ℝ := 2 / Real.sqrt (1 / (2 * (1 + L₀)))
    have hA0 : 0 ≤ A0 := by
      dsimp [A0]
      positivity
    let CD : ℝ := (1 + max 0 (Real.log (1 + Real.sqrt CB))) / Real.log 2 + 1
    have hCD_pos : 0 < CD := by
      dsimp [CD]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hnum : 0 ≤ 1 + max 0 (Real.log (1 + Real.sqrt CB)) := by positivity
      have hdiv : 0 ≤ (1 + max 0 (Real.log (1 + Real.sqrt CB))) / Real.log 2 :=
        div_nonneg hnum hlog2.le
      linarith
    let CK : ℝ := 2 + 2 * A0 + 2 * (CD + 1) + 4
    let Ctrans : ℝ := transConst k Ca L₀
    have hCtrans_ge1 : 1 ≤ Ctrans := one_le_transConst k Ca L₀
    let Cinit : ℝ := (8 * Mstate + 4) ^ (6 * k)
    have hCinit_pos : 0 < Cinit := by
      dsimp [Cinit]
      positivity
    let Bcode : ℝ := Ctrans * (2 : ℝ) ^ (12 * k)
    have hBcode_pos : 0 < Bcode := by
      dsimp [Bcode]
      positivity
    have hBcode_ge1 : 1 ≤ Bcode := by
      dsimp [Bcode]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (12 * k) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have h2nn : 0 ≤ (2 : ℝ) ^ (12 * k) := by positivity
      have h := mul_le_mul_of_nonneg_right hCtrans_ge1 h2nn
      have hb : (2 : ℝ) ^ (12 * k) ≤ Ctrans * (2 : ℝ) ^ (12 * k) := by
        simpa using h
      exact h2.trans hb
    let CinitLog : ℝ := max 0 (Real.log Cinit)
    let BLog : ℝ := max 0 (Real.log Bcode)
    have hCinitLog_nn : 0 ≤ CinitLog := le_max_left _ _
    have hBLog_nn : 0 ≤ BLog := le_max_left _ _
    let Cexp0 : ℝ := CinitLog + (BLog + 1 + 2 * Real.log 2) * CK + 9 * (k : ℝ)
    let Cexp : ℝ := max 1 (Cexp0 + 1)
    have hCexp_pos : 0 < Cexp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hCexp0_le : Cexp0 ≤ Cexp := by
      have h1 : Cexp0 ≤ Cexp0 + 1 := by linarith
      exact h1.trans (le_max_right _ _)
    let C : ℝ := leafStabilityConst k Ca L₀
    have hC_pos : 0 < C := leafStabilityConst_pos k Ca L₀
    refine ⟨C, Cexp, hC_pos, hCexp_pos, ?_⟩
    intro E hE_lip cls N s b hN3 hs hs1 hb_ge δ hδ1 hδ2 Cbad P hnet hsparse
    have hNpos : 0 < N := by linarith
    have hN1 : 1 ≤ N := by linarith
    have hbpos : 0 < b := lt_of_lt_of_le (inv_pos.mpr hNpos) hb_ge
    have hδpos : 0 < δ := lt_of_lt_of_le (inv_pos.mpr hNpos) hδ1
    have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδpos).mpr hδ2
    have hlogN : 1 ≤ Real.log N := one_le_log_of_three_le hN3
    have hpenalty : 0 ≤ (Cbad : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    let D : ℕ := dyadicDepth N CB
    let R : ℝ := 1 + 2 * (2 / δ + A0 + (Cbad : ℝ) * (D + 1))
    let Kmax : ℕ := Nat.ceil R
    have hR_ge1 : 1 ≤ R := by
      dsimp [R]
      have h2 : 0 ≤ 2 / δ := by positivity
      have h3 : 0 ≤ (Cbad : ℝ) * (D + 1) := by positivity
      nlinarith [hA0, h2, h3]
    have hKmax_pos : 1 ≤ Kmax := by
      have hceil : R ≤ (Kmax : ℝ) := by simpa [Kmax] using Nat.le_ceil R
      have h1 : (1 : ℝ) ≤ (Kmax : ℝ) := hR_ge1.trans hceil
      exact_mod_cast h1
    let Cls := { TG : TestGroup k // P TG }
    have hsx_all : ∀ x : Cls, 0 < (x.val).t₁ := by
      intro x
      have htx : (x.val).t₁ = s := (hnet _ x.property).2.1
      rw [htx]
      exact hs

    have hBbound_all : ∀ x : Cls, ∀ (m j : ℕ), j < 2 ^ m →
        intervalB (x.val).toGroupSystem (dyadicLeft (x.val).t₁ m j)
          (dyadicRight (x.val).t₁ m j) ≤ CB * (x.val).N ^ 2 := by
      intro x m j hj
      simpa only [CB, (hnet _ x.property).2.2.1] using (hsparse _ x.property).density m j hj
    have hDgood_all : ∀ x : Cls, ∀ j < 2 ^ D, goodDyadicInterval (x.val) δ D j := by
      intro x j hj
      have hNx : (x.val).N = N := (hnet _ x.property).1
      have hδ1x : (x.val).N⁻¹ ≤ δ := by simpa [hNx] using hδ1
      have hDx : D = dyadicDepth (x.val).N CB := by
        dsimp [D]
        rw [hNx]
      have hj' : j < 2 ^ dyadicDepth (x.val).N CB := by simpa [hDx] using hj
      have hgood := good_dyadic_level_depth (x.val) (hsx_all x) hδ1x hCB (hBbound_all x) hj'
      simpa [hDx] using hgood

    have hMbound_all : ∀ x : Cls, ∀ i,
        ‖(x.val).x i 0‖ ≤ Mstate ∧ ‖(x.val).u i 0‖ ≤ Mstate := by
      intro x i
      simpa only [Mstate, (hnet _ x.property).2.2.2.1] using x.val.hinit i
    have hCbad_class : ∀ x : Cls, ∀ m : ℕ,
        (((x.val).t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + L₀) ≤ 1 / 2) →
        (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval (x.val) m j)).card ≤
          Cbad := by
      intro x m hm

      apply (hsparse _ x.property).levels m
      rwa [(hnet _ x.property).2.2.1]
    have hLeafBound : ∀ x : Cls, (adaptiveTree (x.val) δ D 0 0).leaves ≤ Kmax := by
      intro x
      have hsx := hsx_all x
      have hNx : (x.val).N = N := (hnet _ x.property).1
      have hδ1x : (x.val).N⁻¹ ≤ δ := by simpa [hNx] using hδ1
      have hDx : D = dyadicDepth (x.val).N CB := by
        dsimp [D]
        rw [hNx]
      have hLx : (x.val).L₀ = L₀ := (hnet _ x.property).2.2.1
      have hBadX : ∀ m : ℕ,
          (((x.val).t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + (x.val).L₀) ≤ 1 / 2) →
          (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval (x.val) m j)).card ≤
            Cbad := by
        intro m hm
        exact hCbad_class x m (by simpa [hLx] using hm)
      have hprops := goodDyadicLeaves_props (k := k) (TG := x.val) (δ := δ) (CB := CB)
        (hs := hsx) (hδ1 := hδ1x) (_hδ2 := hδ2) (hCB := hCB)
        (hBbound := hBbound_all x) (Cbad := Cbad) (hBad := hBadX)
      rcases hprops with ⟨h1, h2, h3, hcover, hcard, h6⟩
      have hcardD : ((goodDyadicLeaves (x.val) δ D).card : ℝ) ≤
          1 + 2 * (2 * (x.val).t₁ / δ +
            2 * (x.val).t₁ / Real.sqrt (1 / (2 * (1 + L₀))) +
            (Cbad : ℝ) * (dyadicDepth (x.val).N CB + 1)) := by
        have hc := hcard
        -- hc uses depth `dyadicDepth (x.val).N CB`; rewrite it to D
        simpa [hDx.symm, hLx] using hc
      have hRbound : ((goodDyadicLeaves (x.val) δ D).card : ℝ) ≤ R := by
        rcases hnet _ x.property with ⟨hNx, htx, hLx, hCx, hEx, hGx, hclsx, hFx, hgx⟩
        have hs_le : (x.val).t₁ ≤ 1 := by
          rw [htx]
          exact hs1
        have hsqrt_pos : 0 < Real.sqrt (1 / (2 * (1 + L₀))) := by positivity
        have hterm1 : 2 * (x.val).t₁ / δ ≤ 2 / δ := by
          rw [div_le_div_iff_of_pos_right hδpos]
          nlinarith [hs_le]
        have hterm2 : 2 * (x.val).t₁ / Real.sqrt (1 / (2 * (1 + L₀))) ≤ A0 := by
          dsimp [A0]
          exact div_le_div_of_nonneg_right (by nlinarith [hs_le]) hsqrt_pos.le
        have hDterm : dyadicDepth (x.val).N CB = D := by
          dsimp [D]
          rw [hNx]
        have hcard' : ((goodDyadicLeaves (x.val) δ D).card : ℝ) ≤
            1 + 2 * (2 * (x.val).t₁ / δ +
              2 * (x.val).t₁ / Real.sqrt (1 / (2 * (1 + L₀))) +
              (Cbad : ℝ) * (dyadicDepth (x.val).N CB + 1)) := by
          simpa [hLx] using hcardD
        have hRHS : 1 + 2 * (2 * (x.val).t₁ / δ +
              2 * (x.val).t₁ / Real.sqrt (1 / (2 * (1 + L₀))) +
              (Cbad : ℝ) * (dyadicDepth (x.val).N CB + 1)) ≤ R := by
          rw [hDterm]
          dsimp [R]
          nlinarith [hterm1, hterm2]
        exact hcard'.trans hRHS
      have hcardK : ((goodDyadicLeaves (x.val) δ D).card : ℝ) ≤ (Kmax : ℝ) := by
        have hceil : R ≤ (Kmax : ℝ) := by simpa [Kmax] using Nat.le_ceil R
        exact hRbound.trans hceil
      have hcardNat : (goodDyadicLeaves (x.val) δ D).card ≤ Kmax := by
        exact_mod_cast hcardK
      have hTleaves : (adaptiveTree (x.val) δ D 0 0).leaves =
          (goodDyadicLeaves (x.val) δ D).card := by
        rw [adaptiveTree_leaves_eq_adaptiveLeaves_length]
        exact adaptiveLeaves_length_eq_goodDyadicLeaves (x.val) hsx (hDgood_all x)
      rw [hTleaves]
      exact hcardNat
    let treeOf : Cls → DyadicTree := fun x => adaptiveTree (x.val) δ D 0 0
    let Code := Fin Kmax × (Fin (2 * Kmax) → Bool)
    let codeOf : Cls → Code := fun x => codeOfTree (treeOf x) Kmax (hLeafBound x)
    by_cases hClass : ∃ TG : TestGroup k, P TG
    · rcases hClass with ⟨TG0, hTG0⟩
      let defaultTG : Cls := ⟨TG0, hTG0⟩
      let reference : Code → Cls := fun c =>
        if h : ∃ x : Cls, codeOf x = c then Classical.choose h else defaultTG
      have reference_code : ∀ c : Code, (∃ x : Cls, codeOf x = c) →
          codeOf (reference c) = c := by
        intro c hc
        dsimp [reference]
        rw [dite_eq_left hc]
        exact Classical.choose_spec hc
      let tokenListOfCode : Code → Cls → List (StateToken k) := fun c x =>
        let T := treeOf (reference c)
        List.ofFn (fun i : Fin T.leaves => treeToken T s N b (x.val) i)
      let Pbound : ℝ := Cinit * N ^ (9 * k) * Bcode ^ Kmax
      have hPbound_nonneg : 0 ≤ Pbound := by
        dsimp [Pbound]
        positivity
      have hP : ∃ P : Code → Finset (List (StateToken k)),
          (∀ c x, codeOf x = c → tokenListOfCode c x ∈ P c) ∧
          (∀ c, ((P c).card : ℝ) ≤ Pbound) := by
        have hPpoint : ∀ c : Code, ∃ Q : Finset (List (StateToken k)),
            (∀ x : Cls, codeOf x = c → tokenListOfCode c x ∈ Q) ∧
            ((Q.card : ℝ) ≤ Pbound) := by
          intro c
          by_cases hc : ∃ x : Cls, codeOf x = c
          · let x0 := Classical.choose hc
            have hx0 : codeOf x0 = c := Classical.choose_spec hc
            let T := treeOf x0
            have hTK : T.leaves ≤ Kmax := hLeafBound x0
            let X := { x : Cls // codeOf x = c }
            let val : X → TestGroup k := fun x => x.1.val
            have htree : ∀ x : X, adaptiveTree (val x) δ D 0 0 = T := by
              intro x
              have hxcode : codeOf x.1 = c := x.2
              have hcode : codeOfTree (treeOf x.1) Kmax (hLeafBound x.1) =
                  codeOfTree (treeOf x0) Kmax (hLeafBound x0) := by
                have h1 : codeOf x.1 = codeOf x0 := hxcode.trans hx0.symm
                simpa [codeOf] using h1
              exact tree_eq_of_code_eq (hLeafBound x.1) (hLeafBound x0) hcode
            have hcount := tree_token_count (k := k) hk E L₀ C₀ Emax hL₀ hC₀ hEmax hE_lip
              cls (b := b) (N := N) (s := s) (δ := δ) (D := D) (T := T)
              (X := X) (val := val) (M := Mstate)
              hs hN3 hbpos hMstate hδ2 hCB hCa_ge
              (fun x => hBbound_all x.1) (fun x => hDgood_all x.1) htree
              (fun x => hnet _ x.1.property) (fun x => hMbound_all x.1)
            obtain ⟨Q, hQcov, hQcard⟩ := hcount
            let Qlist := Q.image List.ofFn
            refine ⟨Qlist, ?_, ?_⟩
            · intro x hx
              let x' : X := ⟨x, hx⟩
              have hcov := hQcov x'
              have href : reference c = x0 := by
                dsimp [reference]
                rw [dite_eq_left hc]
              have hpref : PrefixCounting.prefixOf
                  (fun x : X => treeToken T s N b (val x)) x' T.leaves le_rfl =
                  treeToken T s N b (val x') :=
                PrefixCounting.prefixOf_self (fun x : X => treeToken T s N b (val x)) x'
              have hlist : List.ofFn (PrefixCounting.prefixOf
                  (fun x : X => treeToken T s N b (val x)) x' T.leaves le_rfl) =
                  tokenListOfCode c x := by
                rw [hpref]
                dsimp [tokenListOfCode]
                rw [href]
              refine Finset.mem_image.mpr ⟨PrefixCounting.prefixOf
                (fun x : X => treeToken T s N b (val x)) x' T.leaves le_rfl, hcov, ?_⟩
              exact hlist
            · have hcard1 : ((Qlist.card : ℕ) : ℝ) ≤ ((Q.card : ℕ) : ℝ) := by
                exact_mod_cast Finset.card_image_le
              have hcard2 : ((Q.card : ℕ) : ℝ) ≤
                  ((∏ j ∈ Finset.range T.leaves,
                    treeBound k Mstate s N b Ca L₀ T j : ℕ) : ℝ) := by
                exact_mod_cast hQcard
              have hprod := treeBound_prod_le (k := k) (M := Mstate) (s := s) (N := N)
                (b := b) (Ca := Ca) (L0 := L₀) (T := T) hs hNpos hN1 hbpos hb_ge hMstate
              have hbase1 : (1 : ℝ) ≤ transConst k Ca L₀ * (2 : ℝ) ^ (12 * k) := by
                simpa [Bcode] using hBcode_ge1
              have hpow_le : (transConst k Ca L₀ * (2 : ℝ) ^ (12 * k)) ^ T.leaves ≤
                  (transConst k Ca L₀ * (2 : ℝ) ^ (12 * k)) ^ Kmax :=
                pow_le_pow_right₀ hbase1 hTK
              have hprod_le : (8 * Mstate + 4) ^ (6 * k) * N ^ (9 * k) *
                    (transConst k Ca L₀ * (2 : ℝ) ^ (12 * k)) ^ T.leaves ≤
                  (8 * Mstate + 4) ^ (6 * k) * N ^ (9 * k) *
                    (transConst k Ca L₀ * (2 : ℝ) ^ (12 * k)) ^ Kmax := by
                exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
              have hprod' := hprod.trans hprod_le
              calc ((Qlist.card : ℕ) : ℝ) ≤ ((Q.card : ℕ) : ℝ) := hcard1
                _ ≤ ((∏ j ∈ Finset.range T.leaves,
                    treeBound k Mstate s N b Ca L₀ T j : ℕ) : ℝ) := hcard2
                _ ≤ Pbound := by
                    simpa [Pbound, Cinit, Bcode] using hprod'
          · refine ⟨∅, ?_, ?_⟩
            · intro x hx
              exact absurd ⟨x, hx⟩ hc
            · simpa using hPbound_nonneg
        choose P hPusing using hPpoint
        have hPcov : ∀ c x, codeOf x = c → tokenListOfCode c x ∈ P c :=
          fun c => (hPusing c).1
        have hPcard : ∀ c, ((P c).card : ℝ) ≤ Pbound :=
          fun c => (hPusing c).2
        exact ⟨P, hPcov, hPcard⟩
      obtain ⟨P, hPcov, hPcard⟩ := hP
      let records : Finset (Code × List (StateToken k)) :=
        Finset.univ.biUnion (fun c : Code => (P c).image (fun l => (c, l)))
      let M : ℕ := records.card
      let chooseRep : Code → List (StateToken k) → Cls := fun c l =>
        if h : ∃ x : Cls, codeOf x = c ∧ tokenListOfCode c x = l then
          Classical.choose h
        else defaultTG
      have chooseRep_spec : ∀ (c : Code) (l : List (StateToken k))
          (h : ∃ x : Cls, codeOf x = c ∧ tokenListOfCode c x = l),
          codeOf (chooseRep c l) = c ∧ tokenListOfCode c (chooseRep c l) = l := by
        intro c l h
        dsimp [chooseRep]
        rw [dite_eq_left h]
        exact Classical.choose_spec h
      let repOfRecord : ↥records → Cls := fun r => chooseRep r.1.1 r.1.2
      let reps : Fin M → TestGroup k := fun r =>
        (repOfRecord ((Finset.equivFin records).symm r)).val
      refine ⟨M, reps, ?_, ?_, ?_⟩
      · have hrecords_card : (M : ℝ) ≤ (Fintype.card Code : ℝ) * Pbound := by
          have hcard_nat : (Finset.univ.biUnion
              (fun c : Code => (P c).image (fun l => (c, l)))).card ≤
              ∑ c : Code, (P c).card := by
            calc _ ≤ ∑ c ∈ Finset.univ,
                  ((P c).image (fun l => (c, l))).card := Finset.card_biUnion_le
              _ ≤ ∑ c ∈ Finset.univ, (P c).card := by
                  apply Finset.sum_le_sum
                  intro c hc
                  exact Finset.card_image_le
              _ = ∑ c : Code, (P c).card := by simp
          have hcard_real : ((Finset.univ.biUnion
              (fun c : Code => (P c).image (fun l => (c, l)))).card : ℝ) ≤
              ((∑ c : Code, (P c).card : ℕ) : ℝ) := by
            exact_mod_cast hcard_nat
          have hsum_real : ((∑ c : Code, (P c).card : ℕ) : ℝ) ≤
              (Fintype.card Code : ℝ) * Pbound := by
            rw [Nat.cast_sum]
            calc (∑ c : Code, ((P c).card : ℝ)) ≤ ∑ c : Code, Pbound := by
                  apply Finset.sum_le_sum
                  intro c hc
                  exact hPcard c
              _ = (Fintype.card Code : ℝ) * Pbound := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp [M, records]
          exact hcard_real.trans hsum_real
        have hCode_card : Fintype.card Code = Kmax * 2 ^ (2 * Kmax) := by
          dsimp [Code]
          simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        have hKmax_bound : (Kmax : ℝ) ≤ CK * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹) := by
          have hD_bound : (D : ℝ) ≤ CD * Real.log N := by
            have h := dyadicDepth_le_log_bound (N := N) (CB := CB) hN3 hCB
            simpa [D, CD] using h
          have hD1_bound : (D : ℝ) + 1 ≤ (CD + 1) * Real.log N := by
            have h1 : (1 : ℝ) ≤ Real.log N := hlogN
            have hCDnn : 0 ≤ CD := hCD_pos.le
            nlinarith [hD_bound, h1, hCDnn]
          have hR_le : R ≤ (1 + 2 * A0 + 2 * (Cbad : ℝ) * (CD + 1)) * Real.log N +
              4 * δ⁻¹ := by
            dsimp [R]
            rw [div_eq_mul_inv]
            have hCbad_nn : (0 : ℝ) ≤ (Cbad : ℝ) := Nat.cast_nonneg Cbad
            have hlogN1 : (1 : ℝ) ≤ Real.log N := hlogN
            nlinarith [hD1_bound, hlogN1, hA0, hCbad_nn]
          have hR1_le : R + 1 ≤ CK * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹) := by
            have hδinv_nn : 0 ≤ δ⁻¹ := by positivity
            have hCbad_nn : (0 : ℝ) ≤ (Cbad : ℝ) := Nat.cast_nonneg Cbad
            have hCD1_nn : 0 ≤ CD + 1 := by linarith [hCD_pos]
            have hstep1 : R + 1 ≤ (2 + 2 * A0 + 2 * (Cbad : ℝ) * (CD + 1)) *
                Real.log N + 4 * δ⁻¹ := by
              nlinarith [hR_le, hlogN]
            have hcoeff_nn : 0 ≤ 2 + 2 * A0 + 2 * (Cbad : ℝ) * (CD + 1) := by
              positivity
            have hstep2 : (2 + 2 * A0 + 2 * (Cbad : ℝ) * (CD + 1)) * Real.log N +
                4 * δ⁻¹ ≤ CK * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹) := by
              dsimp [CK]

              have h1 : 0 ≤ Real.log N := by linarith
              have h2 : 0 ≤ A0 * (Cbad : ℝ) * Real.log N := by positivity
              have h3 : 0 ≤ (Cbad : ℝ) * Real.log N := by positivity
              have h4 : 0 ≤ CD * Real.log N := by positivity
              have h5 : 0 ≤ CD * δ⁻¹ := by positivity
              have h6 : 0 ≤ A0 * δ⁻¹ := by positivity
              linarith
            exact hstep1.trans hstep2
          have hKmax_le_R1 : (Kmax : ℝ) ≤ R + 1 := by
            have h := Nat.ceil_lt_add_one (show 0 ≤ R by linarith [hR_ge1])
            have h' : (Kmax : ℝ) < R + 1 := by simpa [Kmax] using h
            exact le_of_lt h'
          exact hKmax_le_R1.trans hR1_le
        have hM_le1 : (M : ℝ) ≤ (Kmax : ℝ) * (2 : ℝ) ^ (2 * Kmax) *
            (Cinit * N ^ (9 * k) * Bcode ^ Kmax) := by
          have h := hrecords_card
          rw [hCode_card] at h
          have hcast : ((Kmax * 2 ^ (2 * Kmax) : ℕ) : ℝ) =
              (Kmax : ℝ) * (2 : ℝ) ^ (2 * Kmax) := by
            push_cast
            ring
          rw [hcast] at h
          dsimp [Pbound] at h
          exact h
        have hKexp : (Kmax : ℝ) ≤ Real.exp (Kmax : ℝ) := by
          have h := Real.add_one_le_exp (Kmax : ℝ)
          linarith
        have hA2exp : (2 : ℝ) ^ (2 * Kmax) =
            Real.exp ((2 * Kmax : ℕ) * Real.log 2) := by
          conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          rw [← Real.exp_natCast_mul]
        have hA4exp : N ^ (9 * k) = Real.exp ((9 * k : ℕ) * Real.log N) := by
          conv_lhs => rw [← Real.exp_log hNpos]
          rw [← Real.exp_natCast_mul]
        have hCinit_le_exp : Cinit ≤ Real.exp CinitLog := by
          have hlog : Real.log Cinit ≤ CinitLog := le_max_right _ _
          have h := Real.exp_le_exp.mpr hlog
          rwa [Real.exp_log hCinit_pos] at h
        have hBpow_le_exp : Bcode ^ Kmax ≤ Real.exp ((Kmax : ℝ) * BLog) := by
          have hlog : Real.log Bcode ≤ BLog := le_max_right _ _
          have hpow_eq : Bcode ^ Kmax = Real.exp ((Kmax : ℝ) * Real.log Bcode) := by
            conv_lhs => rw [← Real.exp_log hBcode_pos]
            rw [← Real.exp_natCast_mul]
          rw [hpow_eq]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg Kmax))
        have hprod_le_exp : (Kmax : ℝ) * (2 : ℝ) ^ (2 * Kmax) *
            (Cinit * N ^ (9 * k) * Bcode ^ Kmax) ≤
            Real.exp (Kmax : ℝ) * Real.exp ((2 * Kmax : ℕ) * Real.log 2) *
              (Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) *
                Real.exp ((Kmax : ℝ) * BLog)) := by
          have hA12 : (Kmax : ℝ) * (2 : ℝ) ^ (2 * Kmax) ≤
              Real.exp (Kmax : ℝ) * Real.exp ((2 * Kmax : ℕ) * Real.log 2) := by
            rw [hA2exp]
            exact mul_le_mul_of_nonneg_right hKexp (Real.exp_pos _).le
          have hA345 : Cinit * N ^ (9 * k) * Bcode ^ Kmax ≤
              Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) *
                Real.exp ((Kmax : ℝ) * BLog) := by
            have h34 : Cinit * N ^ (9 * k) ≤
                Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) := by
              rw [hA4exp]
              exact mul_le_mul hCinit_le_exp (le_refl _) (by positivity)
                (Real.exp_pos _).le
            exact mul_le_mul h34 hBpow_le_exp (by positivity) (by positivity)
          exact mul_le_mul hA12 hA345 (by positivity) (by positivity)
        have hcombine :
            Real.exp (Kmax : ℝ) * Real.exp ((2 * Kmax : ℕ) * Real.log 2) *
              (Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) *
                Real.exp ((Kmax : ℝ) * BLog)) =
            Real.exp ((Kmax : ℝ) + (2 * Kmax : ℕ) * Real.log 2 + CinitLog +
              (9 * k : ℕ) * Real.log N + (Kmax : ℝ) * BLog) := by
          have h12 : Real.exp (Kmax : ℝ) * Real.exp ((2 * Kmax : ℕ) * Real.log 2) =
              Real.exp ((Kmax : ℝ) + (2 * Kmax : ℕ) * Real.log 2) := by
            rw [← Real.exp_add]
          have h345 : Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) *
              Real.exp ((Kmax : ℝ) * BLog) =
              Real.exp (CinitLog + (9 * k : ℕ) * Real.log N + (Kmax : ℝ) * BLog) := by
            rw [← Real.exp_add, ← Real.exp_add]
          rw [h12, h345, ← Real.exp_add]
          congr 1
          ring
        have hM_le_exp_sum : (M : ℝ) ≤ Real.exp ((Kmax : ℝ) + (2 * Kmax : ℕ) * Real.log 2 +
            CinitLog + (9 * k : ℕ) * Real.log N + (Kmax : ℝ) * BLog) := by
          calc (M : ℝ) ≤ (Kmax : ℝ) * (2 : ℝ) ^ (2 * Kmax) *
                (Cinit * N ^ (9 * k) * Bcode ^ Kmax) := hM_le1
            _ ≤ Real.exp (Kmax : ℝ) * Real.exp ((2 * Kmax : ℕ) * Real.log 2) *
                (Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) *
                  Real.exp ((Kmax : ℝ) * BLog)) := hprod_le_exp
            _ = Real.exp ((Kmax : ℝ) + (2 * Kmax : ℕ) * Real.log 2 + CinitLog +
                (9 * k : ℕ) * Real.log N + (Kmax : ℝ) * BLog) := hcombine
        let S : ℝ := (Kmax : ℝ) + (2 * Kmax : ℕ) * Real.log 2 + CinitLog +
          (9 * k : ℕ) * Real.log N + (Kmax : ℝ) * BLog
        have hS_le : S ≤ Cexp * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹) := by
          have hX_nn : 0 ≤ ((Cbad : ℝ) + 1) * Real.log N + δ⁻¹ := by linarith [hlogN, hδinv]
          have hX_ge1 : 1 ≤ ((Cbad : ℝ) + 1) * Real.log N + δ⁻¹ := by linarith [hlogN, hδinv]
          have hlogN_le : Real.log N ≤ ((Cbad : ℝ) + 1) * Real.log N + δ⁻¹ := by linarith [hδinv]
          have hlog2_nn : 0 ≤ Real.log 2 :=
            (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
          have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : S ≤ (CinitLog + (BLog + 1 + 2 * Real.log 2) * CK + 9 * (k : ℝ)) *
              (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹) := by
            have hcoef_nn : 0 ≤ 1 + 2 * Real.log 2 + BLog := by positivity
            have hKcoef : (1 + 2 * Real.log 2 + BLog) * (Kmax : ℝ) ≤
                (1 + 2 * Real.log 2 + BLog) * (CK * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹)) :=
              mul_le_mul_of_nonneg_left hKmax_bound hcoef_nn
            have hC : CinitLog ≤ CinitLog * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹) := by
              nlinarith [hCinitLog_nn, hX_ge1]
            have h9 : 9 * (k : ℝ) * Real.log N ≤
                9 * (k : ℝ) * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹) := by
              have hk9 : 0 ≤ 9 * (k : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_left hlogN_le hk9
            have h2K : ((2 * Kmax : ℕ) : ℝ) = 2 * (Kmax : ℝ) := by
              push_cast
              ring
            have h9k : ((9 * k : ℕ) : ℝ) = 9 * (k : ℝ) := by
              push_cast
              ring
            dsimp [S]
            rw [h2K, h9k]
            nlinarith [hKcoef, hC, h9, hBLog_nn, hlog2_nn, hX_nn]
          have h2 : (CinitLog + (BLog + 1 + 2 * Real.log 2) * CK + 9 * (k : ℝ)) =
              Cexp0 := rfl
          have h3 : Cexp0 ≤ Cexp := hCexp0_le
          calc S ≤ Cexp0 * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹) := by simpa [h2] using h1
            _ ≤ Cexp * (((Cbad : ℝ) + 1) * Real.log N + δ⁻¹) := mul_le_mul_of_nonneg_right h3 hX_nn
        exact hM_le_exp_sum.trans (Real.exp_le_exp.mpr hS_le)
      · intro r
        exact (repOfRecord ((Finset.equivFin records).symm r)).property
      · intro TG hTG
        let x : Cls := ⟨TG, hTG⟩
        let c : Code := codeOf x
        let l : List (StateToken k) := tokenListOfCode c x
        have hlP : l ∈ P c := hPcov c x rfl
        have hmem : (c, l) ∈ records := by
          dsimp [records]
          refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ?_⟩
          exact Finset.mem_image.mpr ⟨l, hlP, rfl⟩
        let r0 : ↥records := ⟨(c, l), hmem⟩
        let r : Fin M := (Finset.equivFin records) r0
        let y : Cls := chooseRep c l
        have hchoose : codeOf (chooseRep c l) = c ∧
            tokenListOfCode c (chooseRep c l) = l :=
          chooseRep_spec c l ⟨x, rfl, rfl⟩
        have hycode : codeOf y = c := hchoose.1
        have hylist : tokenListOfCode c y = l := hchoose.2
        have hrep_eq : reps r = y.val := by
          have hsymm : (Finset.equivFin records).symm r = r0 := by
            dsimp [r]
            exact (Finset.equivFin records).symm_apply_apply r0
          dsimp [reps, repOfRecord, y]
          rw [hsymm]
        have hReferenceCode : codeOf (reference c) = c := reference_code c ⟨x, rfl⟩
        let Tref : DyadicTree := treeOf (reference c)
        have hTreeX : treeOf x = Tref := by
          have hcodeeq : codeOfTree (treeOf x) Kmax (hLeafBound x) =
              codeOfTree (treeOf (reference c)) Kmax (hLeafBound (reference c)) := by
            have h1 : codeOf x = codeOf (reference c) := by
              rw [show codeOf x = c from rfl, hReferenceCode]
            simpa [codeOf] using h1
          exact tree_eq_of_code_eq (hLeafBound x) (hLeafBound (reference c)) hcodeeq
        have hTreeY : treeOf y = Tref := by
          have hcodeeq : codeOfTree (treeOf y) Kmax (hLeafBound y) =
              codeOfTree (treeOf (reference c)) Kmax (hLeafBound (reference c)) := by
            have h1 : codeOf y = codeOf (reference c) := by
              rw [hycode, hReferenceCode]
            simpa [codeOf] using h1
          exact tree_eq_of_code_eq (hLeafBound y) (hLeafBound (reference c)) hcodeeq
        have hlist_eq : tokenListOfCode c y = tokenListOfCode c x := by
          rw [hylist]
        have htok_eq : ∀ i : Fin Tref.leaves,
            treeToken Tref s N b y.val i = treeToken Tref s N b x.val i := by
          intro i
          have hfun : (fun i : Fin Tref.leaves => treeToken Tref s N b y.val i) =
              (fun i : Fin Tref.leaves => treeToken Tref s N b x.val i) := by
            apply List.ofFn_inj.mp
            simpa [tokenListOfCode, Tref] using hlist_eq
          exact congrFun hfun i
        have hcover_x : ∀ t ∈ Icc 0 s,
            ∃ p ∈ goodDyadicLeaves (x.val) δ D, t ∈ dyadInterval s p.1 p.2 := by
          intro t ht
          have hsx := hsx_all x
          have hNx : (x.val).N = N := (hnet _ x.property).1
          have hδ1x : (x.val).N⁻¹ ≤ δ := by simpa [hNx] using hδ1
          have hLx : (x.val).L₀ = L₀ := (hnet _ x.property).2.2.1
          have hBadX : ∀ m : ℕ,
              (((x.val).t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + (x.val).L₀) ≤ 1 / 2) →
              (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval (x.val) m j)).card ≤
                Cbad := by
            intro m hm
            exact hCbad_class x m (by simpa [hLx] using hm)
          have hprops := goodDyadicLeaves_props (k := k) (TG := x.val) (δ := δ) (CB := CB)
            (hs := hsx) (hδ1 := hδ1x) (_hδ2 := hδ2) (hCB := hCB)
            (hBbound := hBbound_all x) (Cbad := Cbad) (hBad := hBadX)
          rcases hprops with ⟨h1, h2, h3, hcover, hcard, h6⟩
          have htx : (x.val).t₁ = s := (hnet _ x.property).2.1
          have hDx : D = dyadicDepth (x.val).N CB := by
            dsimp [D]
            rw [hNx]
          have ht' : t ∈ Icc 0 (x.val).t₁ := by simpa [htx] using ht
          rcases hcover t ht' with ⟨p, hp, htp⟩
          refine ⟨p, ?_, ?_⟩
          · have hp' : p ∈ goodDyadicLeaves (x.val) δ (dyadicDepth (x.val).N CB) := hp
            simpa [hDx] using hp'
          · have htp' : t ∈ dyadInterval (x.val).t₁ p.1 p.2 := htp
            simpa [htx] using htp'
        have hleaf_index : ∀ t ∈ Icc 0 s, ∃ i : Fin Tref.leaves,
            t ∈ Icc (dyadicLeft s (DyadicTree.leafAt Tref i).1 (DyadicTree.leafAt Tref i).2)
              (dyadicRight s (DyadicTree.leafAt Tref i).1 (DyadicTree.leafAt Tref i).2) := by
          intro t ht
          rcases hcover_x t ht with ⟨p, hp, htp⟩
          have hsx := hsx_all x
          have hleaves_eq : (adaptiveLeaves (x.val) δ D 0 0).toFinset =
              goodDyadicLeaves (x.val) δ D := by
            have hsub := adaptiveLeaves_toFinset_eq_goodSubLeaves (x.val) (δ := δ) hsx
              (hDgood := hDgood_all x) D 0 0 (by simp) (by simp) (Or.inl rfl)
            rw [hsub]
            exact goodSubLeaves_root (x.val) hsx D
          have hp_adaptive : p ∈ (adaptiveLeaves (x.val) δ D 0 0).toFinset := by
            rw [hleaves_eq]
            exact hp
          have hp_list : p ∈ adaptiveLeaves (x.val) δ D 0 0 :=
            List.mem_toFinset.mp hp_adaptive
          have hleaves_Tref : adaptiveLeaves (x.val) δ D 0 0 =
              DyadicTree.leafPositions Tref 0 0 := by
            have h := adaptiveLeaves_eq_leafPositions (x.val) δ D 0 0
            rw [h]
            rw [show adaptiveTree (x.val) δ D 0 0 = Tref from hTreeX]
          have hp_Tref : p ∈ DyadicTree.leafPositions Tref 0 0 := by
            rwa [hleaves_Tref] at hp_list
          rcases List.mem_iff_get.mp hp_Tref with ⟨i0, hi0⟩
          let i : Fin Tref.leaves := ⟨i0.1, by
              have hlen : (DyadicTree.leafPositions Tref 0 0).length = Tref.leaves :=
                DyadicTree.leafPositions_length Tref 0 0
              rw [← hlen]
              exact i0.2⟩
          refine ⟨i, ?_⟩
          have hleafAt : DyadicTree.leafAt Tref i = p := by
            simpa [DyadicTree.leafAt, i] using hi0
          have htp' : t ∈ dyadInterval s (DyadicTree.leafAt Tref i).1
              (DyadicTree.leafAt Tref i).2 := by
            simpa [hleafAt] using htp
          rw [dyadInterval_eq_Icc_dyadic] at htp'
          exact htp'
        have hleaf_close : ∀ i : Fin Tref.leaves,
            (∀ j : Fin k, ∀ t ∈ Icc (dyadicLeft s (DyadicTree.leafAt Tref i).1
                (DyadicTree.leafAt Tref i).2)
                (dyadicRight s (DyadicTree.leafAt Tref i).1 (DyadicTree.leafAt Tref i).2),
              ‖y.val.x j t - x.val.x j t‖ ≤ C * δ * b) ∧
            (∀ j : Fin k, ∀ t ∈ Icc (dyadicLeft s (DyadicTree.leafAt Tref i).1
                (DyadicTree.leafAt Tref i).2)
                (dyadicRight s (DyadicTree.leafAt Tref i).1 (DyadicTree.leafAt Tref i).2),
              ‖y.val.v j t - x.val.v j t‖ ≤ C * b) := by
          intro i
          have htok := htok_eq i
          have hst := leaf_record_stability (k := k) hk E L₀ C₀ Emax hL₀ hC₀ hEmax hE_lip
            cls (TG₁ := y.val) (TG₂ := x.val) (b := b) (N := N) (s := s) (δ := δ)
            (CB := CB) (Ca := Ca) (D := D) (T := Tref)
            hs hN3 hδ1 hδ2 hbpos hCB hCa_ge
            (hBbound_all y) (hBbound_all x)
            (hDgood_all y) (hDgood_all x)
            hTreeY hTreeX (hnet _ y.property) (hnet _ x.property) i htok
          exact hst
        refine ⟨r, ?_, ?_⟩
        · intro j t ht
          rcases hleaf_index t ht with ⟨i, hti⟩
          have hclose := (hleaf_close i).1 j t hti
          rw [hrep_eq]
          simpa [x, norm_sub_rev] using hclose
        · intro j t ht
          rcases hleaf_index t ht with ⟨i, hti⟩
          have hclose := (hleaf_close i).2 j t hti
          rw [hrep_eq]
          simpa [x, norm_sub_rev] using hclose
    · refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
      · positivity
      · intro r
        exact Fin.elim0 r
      · intro TG hTG
        exact absurd ⟨TG, hTG⟩ hClass

end
end NewtonI.Net

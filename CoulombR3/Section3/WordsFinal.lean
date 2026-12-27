import CoulombR3.Section3.WordsPhysical
import CoulombR3.Section3.WordsAxis
import CoulombR3.Section3.WordsMarked
open Filter SimpleGraph Set MeasureTheory
open scoped Classical ENNReal
namespace CoulombR3.Section3
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 4000000
variable {β γ C c : ℝ}

def ManuscriptBound {n : ℕ} {P Q : GroupSystem n} (B : ExtendedBackground) (p : LocalTestParams)
    (A ζ C_mom C_sec L : ℝ) (R k' M m₁ : ℕ) (D : Full n) (hn : 3 ≤ (n:ℝ))
    (f : Sym2 (Fin n) → LocalEdge P) (g : Sym2 (Fin n) → LocalEdge Q) :=
    let G := (⊤ : SimpleGraph (Fin n))
    let m := blockCount (n:ℝ)
    let hm : 0 < m := one_le_blockCount hn
    let N := (n:ℝ)
    let M_cap := N^ζ
    let L_val := Real.log N
    let A₀ := A
    let T := B.T
    let C_star := 409 + 144 * (R : ℝ) + 8 * (M : ℝ) + 4 * (R : ℝ) * (k' : ℝ)
    let k := kernels f g
    let s := min P.t₁ Q.t₁
    let σ₀ := p.chi/5
    let w_blk := stamps B A f
    let w_tilde_blk := stamps B A g
    let Reg := regularEdges p f g
    let D_e := (Set.toFinite D.edgeSet).toFinset
    let w_tot := fun e => ∑ l : Fin m, w_blk e l
    let w_tilde_tot := fun e => ∑ l : Fin m, w_tilde_blk e l
    let rhs :=
      ENNReal.ofReal (
        ((2 * (max 1 T)^R * (8*L)^(2*R*k')) * L_val ^ (4*R*k')) *
        ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
        walkLn R D_e.card T *
        ((N ^ σ₀)⁻¹) ^ m₁ *
        Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                   supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star))
    (∑' l : ℕ, ∑ W ∈ AdmissibleWalks G D Reg m₁ M l, walkWeight k s W) ≤ rhs ∧
    (∑' l : ℕ, ∑ W ∈ AdmissibleWalks G D Reg m₁ M l, decreasing k s W) ≤ rhs

theorem wordbound (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100)
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) (hC : 0 < C) (hc : 0 < c)
    (hz' : 10*p.lam ≤ ζ) :
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size (firstRank (K:=K) (by omega) δ (-30)) b
    ∃ Cm Cs : ℝ, 1 ≤ Cm ∧ 0 < Cs ∧ ∀ A : ℝ, 0 < A →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
      ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ C A c P)
        (hq : Prefix B p β γ C A c Q),
      let f := labels hn (prefix_info hp).1
      let g := labels hn (prefix_info hq).1
      Control B A f R k K ζ a b δ d Z → Control B A g R k K ζ a b δ d Z →
      ∀ D : Full n, D.Connected → (Set.toFinite D.edgeSet).toFinset.Nonempty →
        graphNullity D.spanningCoe ≤ R →
        (Set.toFinite D.edgeSet).toFinset.card ≤ 200 * blockCount n →
        ∀ M m₁, ManuscriptBound B p A ζ Cm Cs L R k M m₁ D (by exact_mod_cast hn) f g := by

  intro R k
  obtain ⟨Cm,Cs,cm,cs,H⟩ := lemma_3_2_walkintegral_physical B p hk hd hd' hu ha hab hb hz hβ hβγ hγ hC hc hz'
  refine ⟨Cm,Cs,cm,cs,?_⟩
  intro A hA
  obtain ⟨L,hl,hh⟩ := H A hA
  refine ⟨L,hl,?_⟩
  filter_upwards [hh] with Z h
  intro d dp
  filter_upwards [h d dp, word_prefactor (T:=B.T) cs hA hl R k] with n bound pref
  intro hn P Q hp hq f g x y D con ne rank sz M m₁
  have fixed := bound hn P Q hp hq x y D con ne rank sz M m₁
  have log := log_pos_of_three_le (show 3 ≤ (n:ℝ) by exact_mod_cast hn)
  unfold ManuscriptBound
  dsimp only
  rw [reverse_sum]
  apply and_self_iff.mpr
  unfold FixedBound at fixed
  dsimp only at fixed
  apply le_trans fixed
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (walkLn_nonneg R _ B.hT.le)
  exact mul_le_mul_of_nonneg_right pref (by positivity)

end
end CoulombR3.Section3


import CoulombR3.Section2.ReducePaper
import CoulombR3.Section3.WordsBridge
import CoulombR3.Section3.WordsMoment
open Filter
open MeasureTheory Set SimpleGraph CoulombR3.Section2 CoulombR3.Section1
open scoped Classical ENNReal
namespace CoulombR3.Section3
open Sync Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def Projection (D : G.Subgraph) (w h τ : Sym2 V → ℝ) (R k : ℕ) (M : ℝ)
    (U : Finset (Sym2 V)) :=
  U ⊆ (Set.toFinite D.edgeSet).toFinset ∧ U.card ≤ R*k ∧
    (∀ e ∈ U, 0 < h e) ∧ LagLaw D w h τ R M U

theorem project_words {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ A L : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100)
    (hA : 0 < A) (hL : 1 ≤ L) :
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size (firstRank (K:=K) (by omega) δ (-30)) b
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type} [Fintype V] (F : Finset (Sym2 V))
    (w : Sym2 V → ℝ), (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    (∀ j ≤ R, rankSum F (weightP (G:=(⊤ : SimpleGraph V)) (N^ζ) c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
    ∀ (q : Sym2 V → ℝ → ℝ), (∀ e, Monotone (q e)) →
    ¬ Test (· < ·) ⊤ q w k (N^(-a)) (N^b) (N^(-2*a)) →
    ∀ h τ : Sym2 V → ℝ, (∀ e, N^ζ < w e → 0 < h e ∧ Window (q e) (h e) (τ e) (A*Real.log N^2) L) →
    ∀ {G : SimpleGraph V} (D : G.Subgraph), graphNullity D.spanningCoe ≤ R →
    Projection D w h τ R k (N^ζ) (cyclic (above D.spanningCoe w (N^ζ))) := by
  intro R k
  filter_upwards [lemma_2_10_lags hk hd hd' hu ha hab hb hz hA hL] with B base
  intro c hc
  filter_upwards [base c hc] with N lag
  intro V _ F w hw m wl hp hs hr q hq safe h τ win G D rank
  have res {n : ℕ} := lag F w hw wl hp hs hr q hq safe h τ win D.spanningCoe rank (n:=n)
  obtain ⟨E,so⟩ := sorted_exists D.spanningCoe (fun _ => 0)
  obtain ⟨J,hj⟩ := shortest_exists (gap ((fun _ => 0) ∘ E)) R
  refine ⟨?_,(res _ E so J hj).1,?_,fun s E so J hj => (res s E so J hj).2⟩
  · intro e he
    exact (Set.Finite.mem_toFinset _).mpr (mem_above.mp
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he).1)).1
  intro e he
  exact (win e (mem_above.mp ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he).1)).2).1

theorem walk_sum
    {m R M m₁ k' : ℕ} (hm : 0 < m)
    (D : G.Subgraph) (hD_ne : (Set.toFinite D.edgeSet).toFinset.Nonempty)
    (Reg : Set (Sym2 V))
    (hR : (Set.toFinite D.edgeSet).toFinset.card + 1 ≤ (Set.toFinite D.verts).toFinset.card + R)
    (hn : (Set.toFinite D.edgeSet).toFinset.card ≤ 200 * m)
    {M_cap s T N σ₀ A₀ L_val C_mom C_mix C_sec C_star : ℝ}
    (hM : 1 ≤ M_cap) (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (hN : 1 ≤ N) (hσ₀ : 0 ≤ σ₀)
    (hA₀ : 0 < A₀) (hL : 0 < L_val) (hCmom : 0 ≤ C_mom) (hCmix : 0 ≤ C_mix) (hCsec : 0 < C_sec)
    (k : Sym2 V → ℝ → ℝ≥0∞)
    (wm : WordMoments G Reg N σ₀ s C_mom k)
    (binOf : ℝ → Fin m) (hbin_meas : Measurable binOf)
    (hbin_mono : ∀ x y, x ∈ Set.Icc 0 s → y ∈ Set.Icc 0 s → x ≤ y → binOf x ≤ binOf y)
    (w_blk w_tilde_blk : Sym2 V → Fin m → ℝ)
    (hw_blk : ∀ e l, 0 ≤ w_blk e l) (hwt_blk : ∀ e l, 0 ≤ w_tilde_blk e l)
    (U U_tilde : Finset (Sym2 V))
    (hCstar : 409 + 144 * (R : ℝ) + 8 * (M : ℝ) + 4 * (R : ℝ) * (k' : ℝ) ≤ C_star)
    (h_e τ_e h_et τ_et : Sym2 V → ℝ)
    (first : Projection D (fun e => ∑ l, w_blk e l) h_e τ_e R k' M_cap U)
    (second : Projection D (fun e => ∑ l, w_tilde_blk e l) h_et τ_et R k' M_cap U_tilde)
    (hwidthmix : ∀ e ∈ U ∪ U_tilde,
      (∫⁻ x in Set.Icc 0 s, k e x * ENNReal.ofReal
          ((if e ∈ U then aFac U h_e τ_e e x else 0) +
           (if e ∈ U_tilde then aFac U_tilde h_et τ_et e x else 0))) ≤
        ENNReal.ofReal (C_mix * Real.sqrt ((∑ l : Fin m, w_blk e l) * (∑ l : Fin m, w_tilde_blk e l))))
    (hsecant : ∀ e ∈ (Set.toFinite D.edgeSet).toFinset \ (U ∪ U_tilde), ∀ l : Fin m,
      (∫⁻ x in Set.Icc 0 s ∩ binOf ⁻¹' {l}, k e x) ≤
        ENNReal.ofReal (C_sec * A₀ * L_val *
          Real.sqrt ((w_blk e l + prevWeight w_blk e l) *
                     (w_tilde_blk e l + prevWeight w_tilde_blk e l)))) :
    let D_e := (Set.toFinite D.edgeSet).toFinset
    let w_tot := fun e => ∑ l : Fin m, w_blk e l
    let w_tilde_tot := fun e => ∑ l : Fin m, w_tilde_blk e l
    (∑' l : ℕ, ∑ W ∈ AdmissibleWalks G D Reg m₁ M l, walkWeight k s W) ≤
      ENNReal.ofReal (
        (2 * (max 1 T) ^ R * (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k')) *
        ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
        walkLn R D_e.card T *
        ((N ^ σ₀)⁻¹) ^ m₁ *
        Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                   supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) := by
  obtain ⟨matchM,meas,z,bound⟩ := wm
  obtain ⟨u,cu,hu,lu⟩ := first
  obtain ⟨v,cv,hv,lv⟩ := second
  have mem (e) (he : e ∈ (Set.toFinite D.edgeSet).toFinset) : e ∈ G.edgeSet :=
    SimpleGraph.edgeSet_mono D.spanningCoe_le ((Set.Finite.mem_toFinset _).mp he)
  refine lemma_3_2_walkintegral (k':=k') hm D hD_ne Reg ?_ hR hn hM hs0 hsT hN hσ₀
    hA₀ hL hCmom hCmix hCsec k meas z (fun e he => (bound e (mem e he)).2.1)
    (fun e he _ => (bound e (mem e he)).2.2) binOf hbin_meas hbin_mono
    w_blk w_tilde_blk hw_blk hwt_blk U U_tilde u v ?_ hCstar h_e τ_e h_et τ_et hu hv
    (fun t _ => words_lags (fun e => Finset.sum_nonneg fun l _ => hw_blk e l)
      (zero_lt_one.trans_le hM) lu t)
    (fun t _ => words_lags (fun e => Finset.sum_nonneg fun l _ => hwt_blk e l)
      (zero_lt_one.trans_le hM) lv t) hwidthmix hsecant
  · intro e he f hf
    exact matchM e ⟨mem e ((Set.Finite.mem_toFinset _).mpr he.1),he.2⟩ f
      ⟨mem f ((Set.Finite.mem_toFinset _).mpr hf.1),hf.2⟩
  exact (Finset.card_union_le _ _).trans (by rw [mul_assoc]; omega)

end
end CoulombR3.Section3




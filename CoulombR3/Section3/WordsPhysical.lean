import CoulombR3.Section3.WordsJoin
open Filter SimpleGraph Set MeasureTheory
open scoped Classical ENNReal
namespace CoulombR3.Section3
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 900000
variable {β γ C c : ℝ}

def regularEdges {n : ℕ} {P Q : GroupSystem n} (p : LocalTestParams)
    (f : Sym2 (Fin n) → LocalEdge P) (g : Sym2 (Fin n) → LocalEdge Q) :=
  {e | cost 2 n (min P.t₁ Q.t₁) (radius (f e)) (radius (g e)) ≤ (n:ℝ)^(-(p.chi/5))}

def FixedBound {n : ℕ} {P Q : GroupSystem n} (B : ExtendedBackground) (p : LocalTestParams)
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
    let C_mix := 2*(L*(1+L_val)^2)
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
    (∑' l : ℕ, ∑ W ∈ AdmissibleWalks G D Reg m₁ M l, walkWeight k s W) ≤
      ENNReal.ofReal (
        (2 * (max 1 T) ^ R * (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k')) *
        ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
        walkLn R D_e.card T *
        ((N ^ σ₀)⁻¹) ^ m₁ *
        Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                   supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star))

theorem lemma_3_2_walkintegral_physical (B : ExtendedBackground) (p : LocalTestParams)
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
        ∀ M m₁, FixedBound B p A ζ Cm Cs L R k M m₁ D (by exact_mod_cast hn) f g := by
  intro R k
  obtain ⟨Cm,cm,mom⟩ := prefix_moments B p hβ hβγ hγ hC hc (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨Cs,cs,sec⟩ := block_secant B.toVlasovBackground β
  refine ⟨Cm,Cs,cm,cs,?_⟩
  intro A hA
  obtain ⟨n₁,moments⟩ := mom A hA
  obtain ⟨n₂,views⟩ := prefix_views B p hβ hβγ hγ hC hc hA
  obtain ⟨L,hl,paid⟩ := pay_prefix B p hk hd hd' hu ha hab hb hz hβ hβγ hγ hC hc hA hz'
  refine ⟨L,hl,?_⟩
  filter_upwards [paid] with Z z
  intro d dp
  filter_upwards [z d dp,eventually_ge_atTop n₁,eventually_ge_atTop n₂] with n pay n1 n2
  intro hn P Q hp hq f g x y D con ne rank sz M m₁
  obtain ⟨U,h,τ,pr,mix⟩ := pay P hp f x D rank
  obtain ⟨V,h',τ',pr',mix'⟩ := pay Q hq g y D rank
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have hl0 : 0 < L := zero_lt_one.trans_le hl
  have wm : WordMoments ⊤ (regularEdges p f g) n (p.chi/5) (min P.t₁ Q.t₁) Cm
      (kernels f g) := moments n n1 hn P Q hp hq
  obtain ⟨nn,sum,prev⟩ := stamp_law hp h3 hA f
  obtain ⟨nn',sum',prev'⟩ := stamp_law hq h3 hA g
  have eq : (fun e => ∑ l, stamps B A f e l) = total B A f := funext sum
  have eq' : (fun e => ∑ l, stamps B A g e l) = total B A g := funext sum'
  have s0 := le_min (prefix_info hp).2.2.1 (prefix_info hq).2.2.1
  have st := (min_le_left P.t₁ Q.t₁).trans (prefix_info hp).2.2.2
  have r := (embed_rank con).trans rank
  unfold graphNullity at r
  rw [coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr con.coe,Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (Set.toFinite D.edgeSet),
    Set.ncard_eq_toFinset_card _ (Set.toFinite D.verts)] at r
  obtain ⟨bin,mono,_⟩ := bin_law B.hT h3
  unfold FixedBound
  dsimp only
  refine walk_sum (G:=(⊤ : SimpleGraph (Fin n))) (C_star:=409 + 144 * (R : ℝ) + 8 * (M : ℝ) + 4 * (R : ℝ) * (k : ℝ)) (M_cap:=(n:ℝ)^ζ) (T:=B.T) (s:=min P.t₁ Q.t₁) (N:=(n:ℝ)) (M:=M) (m₁:=m₁) (R:=R) (k':=k) (one_le_blockCount h3) D ne
    (regularEdges p f g) (Nat.sub_le_iff_le_add'.mp r) sz (Real.one_le_rpow h1 (ha.trans (hab.trans hb)).le)
    s0 st h1 (by positivity [p.chi_pos] : 0 ≤ p.chi/5) hA (log_pos_of_three_le h3)
    (zero_le_one.trans cm) (by positivity : 0 ≤ 2*(L*(1+Real.log n)^2)) cs
    (kernels f g) wm (wordBin B.T h3) bin (fun _ _ _ _ le => mono le)
    _ _ nn nn' U V le_rfl h τ h' τ' (by rw [eq]; exact pr) (by rw [eq']; exact pr') ?_ ?_
  · intro e _
    rw [sum,sum']
    have x1 := mix_pair (s:=min P.t₁ Q.t₁) (N:=(n:ℝ)) (r:=radius (f e)) (q:=radius (g e))
      (U:=U) (V:=V) (h:=h) (τ:=τ) (h':=h') (τ':=τ') (L:=L*(1+Real.log n)^2)
      (w:=weight B A (f e)) (v:=weight B A (g e)) e (wm.2.1 e)
      (fun he => mix e he Q hq (g e)) (fun he => by rw [min_comm]; exact mix' e he P hp (f e))
    apply le_trans _ x1
    apply lintegral_mono
    intro t
    by_cases hu : e ∈ U <;> by_cases hv : e ∈ V <;> simp only [hu,hv,↓reduceIte,kernels,le_refl]
  intro e _ l
  rw [← prev,← prev']
  exact sec h3 hA st (f e) (g e)
    (views n n2 P hp (f e) _ s0 (min_le_left ..))
    (views n n2 Q hq (g e) _ s0 (min_le_right ..)) l

end
end CoulombR3.Section3


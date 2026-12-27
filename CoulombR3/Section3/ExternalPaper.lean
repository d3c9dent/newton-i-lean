import CoulombR3.Section3.ExternalSelected
import CoulombR3.Section3.ExternalUniform
open SimpleGraph Set MeasureTheory Filter
open scoped Classical ENNReal Topology
namespace CoulombR3.Section3.Exterior
open Section1 Section2 Section2.Sync Section2.Repeat
noncomputable section
set_option maxHeartbeats 4000000

def cutoff (R M k : ℕ) : ℝ := 409+144*(R:ℝ)+8*(M:ℝ)+4*(R:ℝ)*(k:ℝ)
def pref (T L N : ℝ) (R k : ℕ) :=
  (2 * (max 1 T)^R * (8*L)^(2*R*k)) * Real.log N ^ (4*R*k)

theorem outside_costs (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ α ε : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100)
    {β γ C c : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) (hC : 0 < C) (hc : 0 < c)
    (hz' : 10*p.lam ≤ ζ) (hal : 0 < α) (he : 0 < ε) (hes : ε < min α (p.chi/5)/100) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size g b
    let σ := p.chi/5
    let M := ⌈40/σ⌉₊
    α*(R:ℝ) < 1 →
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, 0 < d → d ≤ 1 →
    ∃ Amax : ℝ, 0 < Amax ∧ ∀ A : ℝ, 0 < A → A ≤ Amax → ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ C A c P)
      (hq : Prefix B p β γ C A c Q) (F : Finset (Sym2 (Fin n))) (H : Full n),
      let f := labels hn (prefix_info hp).1
      let g' := labels hn (prefix_info hq).1
      let N := (n:ℝ)
      let s := min P.t₁ Q.t₁
      let ker := kernels f g'
      let r : Rules (Fin n) := ⟨H,F,regularEdges p f g',⌈d*Real.log N⌉₊,M,K,g,δ⟩
      Selected K g R δ α ε ζ d Z N F H (total B A f) (stamps B A f) →
      Selected K g R δ α ε ζ d Z N F H (total B A g') (stamps B A g') →
      ¬ Test (· < ·) ⊤ (qtime B A f) (total B A f) k (N^(-a)) (N^b) (N^(-2*a)) →
      ¬ Test (· < ·) ⊤ (qtime B A g') (total B A g') k (N^(-a)) (N^b) (N^(-2*a)) →
      ∀ Y : ℝ, 1 ≤ Y →
       (∀ i t, t ∈ Icc (0:ℝ) s → ∀ l, stopped r false ker Y l (start i) t ≤
         ENNReal.ofReal (N^(1+δ+3*ε) + N^(-15:ℝ)*Y)) ∧
       returnCost r ker Y s ≤ ENNReal.ofReal (N^(4*ε-min α σ) + N^(-15:ℝ)*Y) := by
  intro g R k σ M ar
  have sp : 0 < σ := by unfold σ; positivity [p.chi_pos]
  have hsmall : σ < p.lam := by unfold σ LocalTestParams.chi; linarith [p.hnu_lt,p.hlam_pos]
  have es : ε < σ/100 := hes.trans_le (by gcongr; exact min_le_right ..)
  have eu : ε < 1 := by linarith
  have ez : 2*ε < ζ := by linarith
  have e10 : 2*ε < 1/10 := by linarith
  have mp : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have mm : 40 ≤ (M:ℝ)*σ := (div_le_iff₀ sp).mp (Nat.le_ceil _)
  have cp : 0 ≤ cutoff R M k := by unfold cutoff; positivity
  obtain ⟨Cm,Cs,cm,cs,words⟩ := wordbound_uniform B p hk hd hd' hu ha hab hb hz hβ hβγ hγ hC hc hz'
  let C8 := 4*Real.exp (4*Cm)*Cs
  have c8 : 0 < C8 := by unfold C8; positivity
  filter_upwards [words,prepare hk hd (hd'.trans hu) hal he ez cp ar] with Z word sel
  intro d dp du
  let D := 1*B.T*C8*Real.exp (244/d)
  have dd : 0 < D := by unfold D; positivity [B.hT]
  refine ⟨(ε/2)/D,by positivity,?_⟩
  intro A ap au
  have small : 1*B.T*C8*A*Real.exp (244/d) ≤ ε/2 := by
    have u := (le_div_iff₀ dd).mp au
    unfold D at u
    linarith
  obtain ⟨L,hl,ww⟩ := word A ap
  obtain ⟨n₀,ex⟩ := exceptional_edges B p hβ hβγ hγ hC hc (by norm_num : (0:ℝ) ≤ 2) ap
  filter_upwards [ww d dp,tendsto_natCast_atTop_atTop.eventually (sel d dp),
    tendsto_natCast_atTop_atTop.eventually (factorial_pay he eu.le dp B.hT.le ap c8.le R small),
    tendsto_natCast_atTop_atTop.eventually (log_count (T:=B.T) he dp hl R k),
    eventually_ge_atTop n₀] with n use prep fac cnt en
  intro hn P Q hp hq F H f g' N s ker r x y tx ty Y hy
  have hn3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn2 : 2 ≤ N := by unfold N; linarith
  have ln : 0 < Real.log N := log_pos_of_three_le hn3
  have bl : 0 < blockCount (n:ℝ) := one_le_blockCount hn3
  have nm : 0 < r.n := Nat.ceil_pos.mpr (mul_pos dp ln)
  have su : s ≤ 1 := (min_le_left ..).trans ((prefix_info hp).2.2.2.trans B.hT_le_one)
  obtain ⟨wp,nn,mass⟩ := physical_weights hp hn3 ap f
  obtain ⟨wq,qq,mass'⟩ := physical_weights hq hn3 ap g'
  have one := prep bl F H _ wp _ nn mass x r.reg M
  have two := prep bl F H _ wq _ qq mass' y r.reg M
  have reg : ∀ i j, i ∈ H.verts → j ∉ H.verts → s(i,j) ∈ r.reg := by
    intro i j ij out
    have ne : i ≠ j := fun e => out (e ▸ ij)
    apply regular_cross hp hq hn ap s(i,j) (by simpa using ne) e10 _ (one.2.2.1 i j ij out)
    intro u v l a
    exact (ex n en P Q hp hq u v l a).2 ε e10
  have ready' : Ready r R := ready hk hd (hd'.trans hu) rfl rfl one.1 one.2.1 nm mp reg
  have mk : ∀ e, Measurable (ker e) := fun e =>
    (minimum_cost (by linarith : 0 < (n:ℝ)) (by norm_num : (0:ℝ) ≤ 2)
      (le_min (prefix_info hp).2.2.1 (prefix_info hq).2.2.1)
      (regular (f e) (prefix_info hp).2.1 (min_le_left ..))
      (regular (g' e) (prefix_info hq).2.1 (min_le_right ..))).1
  let u := supportMass (V:=Fin n) bl N ζ (cutoff R M k) (total B A f) (stamps B A f)
  let v := supportMass (V:=Fin n) bl N ζ (cutoff R M k) (total B A g') (stamps B A g')
  have pp : 0 ≤ pref B.T L N R k := by unfold pref; positivity
  refine stopped_costs ready' he hal sp eu mm hn2 pp c8.le ap.le B.hT.le cnt ker s su mk u v
    (fun D => supportF_nonneg bl D (capFactor_pos _ _ _).le _ nn _)
    (fun D => supportF_nonneg bl D (capFactor_pos _ _ _).le _ qq _) ?_
    (fun ret i j hi hj => ⟨one.2.2.2 ret i j hi hj,two.2.2.2 ret i j hi hj⟩) fac Y hy
  intro D con ne sz rank m
  have sn : r.n ≤ blockCount (n:ℝ) := Nat.ceil_mono (mul_le_of_le_one_left ln.le du)
  have card : (Set.toFinite D.edgeSet).toFinset.card = D.edgeSet.ncard :=
    (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  have pos : (Set.toFinite D.edgeSet).toFinset.Nonempty := by
    obtain ⟨e,h⟩ := ne
    exact ⟨e,by simpa using h⟩
  have ww' := (use hn P Q hp hq ⟨⟨F,x.1⟩,tx⟩ ⟨⟨F,y.1⟩,ty⟩ D con pos rank
    (by omega) M m).1
  rw [card,show (fun e => ∑ l, stamps B A f e l) = total B A f from funext mass,
    show (fun e => ∑ l, stamps B A g' e l) = total B A g' from funext mass'] at ww'
  exact ww'

theorem proposition_3_2_outside (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ α ε : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100)
    {β γ C c : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) (hC : 0 < C) (hc : 0 < c)
    (hz' : 10*p.lam ≤ ζ) (hal : 0 < α) (he : 0 < ε) (hes : ε < min α (p.chi/5)/100) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size g b
    let σ := p.chi/5
    let M := ⌈40/σ⌉₊
    α*(R:ℝ) < 1 →
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, 0 < d → d ≤ 1 →
    ∃ Amax : ℝ, 0 < Amax ∧ ∀ A : ℝ, 0 < A → A ≤ Amax → ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ C A c P)
      (hq : Prefix B p β γ C A c Q) (F : Finset (Sym2 (Fin n))) (H : Full n),
      let f := labels hn (prefix_info hp).1
      let g' := labels hn (prefix_info hq).1
      let N := (n:ℝ)
      let s := min P.t₁ Q.t₁
      let ker := kernels f g'
      let r : Rules (Fin n) := ⟨H,F,regularEdges p f g',⌈d*Real.log N⌉₊,M,K,g,δ⟩
      Selected K g R δ α ε ζ d Z N F H (total B A f) (stamps B A f) →
      Selected K g R δ α ε ζ d Z N F H (total B A g') (stamps B A g') →
      ¬ Test (· < ·) ⊤ (qtime B A f) (total B A f) k (N^(-a)) (N^b) (N^(-2*a)) →
      ¬ Test (· < ·) ⊤ (qtime B A g') (total B A g') k (N^(-a)) (N^b) (N^(-2*a)) →
      ∀ X : Signal (Fin n), equation r ker s X → (∀ i, X i s ≠ ⊤) →
      (∀ i ∈ H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ 1) →
      (∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal (N^2)) ∧
      returned r ker X s ≤ ENNReal.ofReal (N^(-min α σ/2)) := by
  intro g R k σ M ar
  have hu' : min α σ < 1 := by
    apply lt_of_le_of_lt (min_le_right ..)
    unfold σ LocalTestParams.chi
    linarith [p.hnu_lt, p.hlam_pos]
  filter_upwards [outside_costs B p hk hd hd' hu ha hab hb hz hβ hβγ hγ hC hc hz' hal he hes ar]
    with Z h
  intro d dp du
  obtain ⟨Amax,pos,a⟩ := h d dp du
  refine ⟨Amax,pos,?_⟩
  intro A ap au
  filter_upwards [a A ap au, absorb_stopped (hd'.trans hu) he hes hu'] with n pay use
  intro hn P Q hp hq F H f g' N s ker r x y tx ty X eq finite inside
  exact use hn hp hq r X eq finite inside (pay hn P Q hp hq F H x y tx ty)

end
end CoulombR3.Section3.Exterior


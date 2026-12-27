import CoulombR3.Section3.WordsWidth
import CoulombR3.Section3.WordsPaper
import CoulombR3.Section3.WordsBlocks
open Filter SimpleGraph Set MeasureTheory
open scoped Classical ENNReal
namespace CoulombR3.Section3
open Section1 Section2 Section2.Repeat Section2.Sync
noncomputable section
set_option maxHeartbeats 3000000
variable {n : ℕ} {P Q : GroupSystem n} {B : ExtendedBackground} {p : LocalTestParams}
  {β γ C A c : ℝ}

def stamps (B : ExtendedBackground) (A : ℝ) (f : Sym2 (Fin n) → LocalEdge P) :=
  fun e => blockList B.T A P (f e)

lemma stamp_law (hp : Prefix B p β γ C A c P) (hn : 3 ≤ (n:ℝ)) (ha : 0 < A)
    (f : Sym2 (Fin n) → LocalEdge P) :
    (∀ e l, 0 ≤ stamps B A f e l) ∧
    (∀ e, ∑ l, stamps B A f e l = P.totalWeight (f e).left (f e).right B.T A) ∧
    (∀ e l, P.blockWeight (f e).left (f e).right B.T A l.val + blockList B.T A P (f e) l =
      stamps B A f e l + prevWeight (stamps B A f) e l) := by
  have info := prefix_info hp
  obtain ⟨_,_,_,_,_,sys,_⟩ := hp
  have eq := sys.2.2.2.2.1
  refine ⟨fun e l => P.blockWeight_nonneg B.hT ha (by rwa [eq])
    (regular (f e) info.2.1 le_rfl).pos info.2.2.1 (l.val+1),?_,?_⟩
  · intro e
    unfold GroupSystem.totalWeight
    rw [eq]
    apply Finset.sum_bij (fun l _ => l.val+1)
    · intro l _; exact Finset.mem_Icc.mpr ⟨by omega,l.isLt⟩
    · intro i _ j _ h; exact Fin.ext (by omega)
    · intro l hl
      obtain ⟨x,y⟩ := Finset.mem_Icc.mp hl
      exact ⟨⟨l-1,by omega⟩,Finset.mem_univ _,Nat.sub_add_cancel x⟩
    · intros; rfl
  intro e l
  rw [add_comm]
  congr 1
  unfold prevWeight stamps blockList
  split
  · simp [Nat.sub_add_cancel (show 1 ≤ l.val by omega)]
  · simp [show l.val = 0 by omega,GroupSystem.blockWeight]

def kernels (f : Sym2 (Fin n) → LocalEdge P) (g : Sym2 (Fin n) → LocalEdge Q) :=
  fun e => wordKernel 2 n (min P.t₁ Q.t₁) (radius (f e)) (radius (g e))

lemma mix_pair {s N : ℝ} {r q : ℝ → ℝ} {U V : Finset (Sym2 (Fin n))}
    {h τ h' τ' : Sym2 (Fin n) → ℝ} {L w v : ℝ} (e : Sym2 (Fin n))
    (meas : Measurable (wordKernel 2 N s r q))
    (x : e ∈ U → Mix N s r q (h e) (τ e) ≤ ENNReal.ofReal (L * Real.sqrt (w*v)))
    (y : e ∈ V → Mix N s q r (h' e) (τ' e) ≤ ENNReal.ofReal (L * Real.sqrt (v*w))) :
    (∫⁻ t in Icc (0:ℝ) s, wordKernel 2 N s r q t * ENNReal.ofReal
      ((if e ∈ U then aFac U h τ e t else 0) + (if e ∈ V then aFac V h' τ' e t else 0))) ≤
        ENNReal.ofReal (2*L*Real.sqrt (w*v)) := by
  let a := fun t => if e ∈ U then aFac U h τ e t else 0
  let b := fun t => if e ∈ V then aFac V h' τ' e t else 0
  let k := wordKernel 2 N s r q
  have ma : Measurable a := by
    unfold a; by_cases m : e ∈ U
    · simpa only [m,↓reduceIte] using measurable_aFac U h τ e
    simp [m,measurable_const]
  have sym : k = wordKernel 2 N s q r := by
    funext t
    unfold k wordKernel secantKernel
    simp only [mul_right_comm N (r _),add_comm (r _)⁻¹]
  have ha : (∫⁻ t in Icc (0:ℝ) s, k t * ENNReal.ofReal (a t)) ≤ ENNReal.ofReal (L*Real.sqrt (w*v)) := by
    by_cases m : e ∈ U
    · simpa only [a,m,↓reduceIte,aFac,Mix] using x m
    simp [a,m]
  have hb : (∫⁻ t in Icc (0:ℝ) s, k t * ENNReal.ofReal (b t)) ≤ ENNReal.ofReal (L*Real.sqrt (w*v)) := by
    rw [sym,mul_comm w v]
    by_cases m : e ∈ V
    · simpa only [b,m,↓reduceIte,aFac,Mix] using y m
    simp [b,m]
  calc
    _ ≤ ∫⁻ t in Icc (0:ℝ) s, k t * ENNReal.ofReal (a t) + k t * ENNReal.ofReal (b t) := by
      apply lintegral_mono
      intro t
      dsimp only
      rw [← mul_add]
      exact mul_le_mul' le_rfl ENNReal.ofReal_add_le
    _ ≤ _ := by
      have mm : Measurable (fun t => k t * ENNReal.ofReal (a t)) := meas.mul ma.ennreal_ofReal
      rw [lintegral_add_left mm,mul_assoc,two_mul]
      simpa only [← two_mul, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] using add_le_add ha hb

def total (B : ExtendedBackground) (A : ℝ) (f : Sym2 (Fin n) → LocalEdge P) :=
  fun e => weight B A (f e)

def qtime (B : ExtendedBackground) (A : ℝ) (f : Sym2 (Fin n) → LocalEdge P) :=
  fun e => edgeQ (f e) B.T B.Tbar A P.t₁

def Control (B : ExtendedBackground) (A : ℝ) (f : Sym2 (Fin n) → LocalEdge P)
    (R k K : ℕ) (ζ a b δ d Z : ℝ) :=
  (∃ F, ∀ j ≤ R, rankSum F (weightP (G:=(⊤ : SimpleGraph (Fin n))) ((n:ℝ)^ζ) d Z
    (Real.log n) (total B A f) (stamps B A f)) j ≤ (n:ℝ)^rankThreshold K δ j) ∧
  ¬ Test (· < ·) ⊤ (qtime B A f) (total B A f) k ((n:ℝ)^(-a)) ((n:ℝ)^b) ((n:ℝ)^(-2*a))

abbrev Full (n : ℕ) := (⊤ : SimpleGraph (Fin n)).Subgraph

def Paid (B : ExtendedBackground) (p : LocalTestParams) (β γ C A c : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (R k : ℕ) (ζ L : ℝ) (D : Full n) :=
  ∃ U h τ, Projection D (total B A f) h τ R k ((n:ℝ)^ζ) U ∧
    ∀ e ∈ U, ∀ Q : GroupSystem n, Prefix B p β γ C A c Q → ∀ g : LocalEdge Q,
      Mix n (min P.t₁ Q.t₁) (radius (f e)) (radius g) (h e) (τ e) ≤
        ENNReal.ofReal (L * Real.sqrt (total B A f e * weight B A g))

theorem pay_prefix (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100)
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) (hC : 0 < C) (hc : 0 < c)
    (hA : 0 < A) (hz' : 10*p.lam ≤ ζ) :
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size (firstRank (K:=K) (by omega) δ (-30)) b
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
      ∀ P : GroupSystem n, Prefix B p β γ C A c P → ∀ f : Sym2 (Fin n) → LocalEdge P,
        Control B A f R k K ζ a b δ d Z → ∀ D : Full n, graphNullity D.spanningCoe ≤ R →
        Paid B p β γ C A c f R k ζ (L*(1+Real.log n)^2) D := by
  intro R k
  obtain ⟨Y,M,L,hy,hm,hl,n₀,law⟩ := windows_mix B p hβ hβγ hγ hC hA hc hz'
  refine ⟨L,hl,?_⟩
  filter_upwards [project_words hk hd hd' hu ha hab hb hz hy hm] with Z pr
  intro d dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (pr d dp),eventually_ge_atTop n₀,
    eventually_ge_atTop 3] with n use hn h3
  rintro P hp f ⟨⟨F,rank⟩,safe⟩ D rd
  have h3r : 3 ≤ (n:ℝ) := by exact_mod_cast h3
  have np : 3 ≤ P.N := by
    obtain ⟨_,_,_,_,_,sys,_⟩ := hp
    rwa [sys.2.2.2.2.1]
  have w (e) : 0 ≤ total B A f e := by
    unfold total
    rw [← omega_weight hp np hA]
    exact measureReal_nonneg
  have mono (e) : Monotone (qtime B A f e) :=
    (omega_law (f e) (prefix_info hp).2.1 B.hT B.hTbar hA np).mono _
  obtain ⟨nn,sum,_⟩ := stamp_law hp h3r hA f
  have ex (e) (he : (n:ℝ)^ζ < total B A f e) : ∃ u v, (0 < u ∧ Window (qtime B A f e) u v (Y*Real.log n^2) M) ∧
      ∀ Q : GroupSystem n, Prefix B p β γ C A c Q → ∀ g : LocalEdge Q,
        Mix n (min P.t₁ Q.t₁) (radius (f e)) (radius g) u v ≤
          ENNReal.ofReal (L*(1+Real.log n)^2*Real.sqrt (total B A f e * weight B A g)) := by
    obtain ⟨u,v,x,y,z⟩ := law hn P hp (f e) he
    exact ⟨u,v,⟨x,y⟩,z⟩
  choose! h τ win mix using ex
  refine ⟨_,h,τ,use F _ w _ nn sum rank _ mono safe h τ win D rd,?_⟩
  intro e he
  exact mix e (mem_above.mp ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he).1)).2

end
end CoulombR3.Section3


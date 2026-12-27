import CoulombR3.Section1.TestGroupRestrict
import CoulombR3.Section3.WordsMoment
import CoulombR3.Section3.WordsIntegral
open MeasureTheory Set SimpleGraph CoulombR3.Section2 CoulombR3.Section1
open scoped Classical ENNReal
namespace CoulombR3.Section3
open Sync Repeat
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type} [Fintype V] {G : SimpleGraph V}
lemma word_block_agree {k₁ k₂ : ℕ} (S₁ : GroupSystem k₁)
    (S₂ : GroupSystem k₂) (i₁ j₁ : Fin k₁) (i₂ j₂ : Fin k₂)
    (hN : S₁.N = S₂.N)
    (hx₁ : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.x i₁ t = S₂.x i₂ t)
    (hx₂ : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.x j₁ t = S₂.x j₂ t)
    (hv₁ : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.v i₁ t = S₂.v i₂ t)
    (hv₂ : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.v j₁ t = S₂.v j₂ t)
    (h0₁ : S₁.t₀ = 0) (h0₂ : S₂.t₀ = 0)
    (hts : S₁.t₁ ≤ S₂.t₁) (hN3 : 3 ≤ S₁.N)
    (T A₀ : ℝ) (hT : 0 < T) (hA : 0 < A₀)
    (hsim₁ : S₁.sim i₁ j₁) (hsim₂ : S₂.sim i₂ j₂)
    (hsep₂ : ∀ t ∈ Icc (0 : ℝ) S₂.t₁, 0 < S₂.r i₂ j₂ t) :
    ∀ l, S₁.blockWeight i₁ j₁ T A₀ l ≤ S₂.blockWeight i₂ j₂ T A₀ l := by
  classical
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) S₁.t₁ := by
    refine ⟨le_rfl, ?_⟩
    rw [← h0₁]
    exact S₁.ht
  have hr_eq : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.r i₁ j₁ t = S₂.r i₂ j₂ t := by
    intro t ht
    unfold GroupSystem.r
    rw [hx₁ t ht, hx₂ t ht]
  have hq_eq : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.qScale i₁ j₁ t = S₂.qScale i₂ j₂ t := by
    intro t ht
    unfold GroupSystem.qScale GroupSystem.vRel
    rw [hr_eq t ht, hN, hv₁ t ht, hv₂ t ht]
  have hIeq : ∀ J, MeasurableSet J → J ⊆ Icc (0 : ℝ) S₁.t₁ →
      S₁.I_int i₁ j₁ J = S₂.I_int i₂ j₂ J := by
    intro J hJmeas hJsub
    unfold GroupSystem.I_int
    rw [hN]
    congr 1
    refine setIntegral_congr_fun hJmeas ?_
    intro t ht
    dsimp only
    rw [hr_eq t (hJsub ht)]
  have hWeq : ∀ J, MeasurableSet J → J ⊆ Icc (0 : ℝ) S₁.t₁ →
      S₁.W_int i₁ j₁ J = S₂.W_int i₂ j₂ J := by
    intro J hJmeas hJsub
    unfold GroupSystem.W_int
    rw [hN]
    congr 1
    refine setIntegral_congr_fun hJmeas ?_
    intro t ht
    dsimp only
    rw [hr_eq t (hJsub ht), hq_eq t (hJsub ht)]
  have hsep₁ : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, 0 < S₁.r i₁ j₁ t := by
    intro t ht
    rw [hr_eq t ht]
    exact hsep₂ t ⟨ht.1, le_trans ht.2 hts⟩
  have hN3₂ : 3 ≤ S₂.N := by simpa [hN] using hN3
  have hApos : 0 < (A₀ * Real.log S₂.N)⁻¹ := by
    have hL : 0 < Real.log S₂.N := log_pos_of_three_le hN3₂
    positivity
  have hbl_pos : 0 < (blockLen T S₂.N)⁻¹ := by
    have hℓ : 0 < blockLen T S₂.N := blockLen_pos hT hN3₂
    positivity
  have hbw : ∀ l : ℕ,
      S₁.blockWeight i₁ j₁ T A₀ l ≤ S₂.blockWeight i₂ j₂ T A₀ l := by
    intro l
    by_cases hl : l = 0
    · subst l
      simp [GroupSystem.blockWeight]
    · have hIle' : S₂.I_int i₂ j₂ (blockTrunc T S₂.N S₁.t₁ l) ≤
          S₂.I_int i₂ j₂ (blockTrunc T S₂.N S₂.t₁ l) :=
        GroupSystem.I_int_blockTrunc_le S₂ i₂ j₂ h0₂ hsep₂ T hts l
      have hWle' : S₂.W_int i₂ j₂ (blockTrunc T S₂.N S₁.t₁ l) ≤
          S₂.W_int i₂ j₂ (blockTrunc T S₂.N S₂.t₁ l) :=
        GroupSystem.W_int_blockTrunc_le S₂ i₂ j₂ h0₂ hsim₂ hsep₂ T hts l
      have hinit' : (if l = 1 then
            (S₂.N * S₁.r i₁ j₁ 0 ^ 2 * S₁.qScale i₁ j₁ 0 ^ 2)⁻¹ else 0) =
          (if l = 1 then
            (S₂.N * S₂.r i₂ j₂ 0 ^ 2 * S₂.qScale i₂ j₂ 0 ^ 2)⁻¹ else 0) := by
        rw [hr_eq 0 h0mem, hq_eq 0 h0mem]
      unfold GroupSystem.blockWeight
      simp only [hl, ite_false]
      rw [hN]
      have hIeq_b : S₁.I_int i₁ j₁ (blockTrunc T S₂.N S₁.t₁ l) =
          S₂.I_int i₂ j₂ (blockTrunc T S₂.N S₁.t₁ l) :=
        hIeq _ (blockTrunc_measurableSet _ _ _ _) (blockTrunc_subset_Icc _ _ _ _)
      have hWeq_b : S₁.W_int i₁ j₁ (blockTrunc T S₂.N S₁.t₁ l) =
          S₂.W_int i₂ j₂ (blockTrunc T S₂.N S₁.t₁ l) :=
        hWeq _ (blockTrunc_measurableSet _ _ _ _) (blockTrunc_subset_Icc _ _ _ _)
      rw [hinit', hIeq_b, hWeq_b]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hApos)
      have hbl_nonneg : 0 ≤ (blockLen T S₂.N)⁻¹ := le_of_lt hbl_pos
      have h1 := mul_le_mul_of_nonneg_left hIle' hbl_nonneg
      linarith [h1, hWle']
  exact hbw

variable {n : ℕ} {P Q : GroupSystem n}

def View (P : GroupSystem n) (B : VlasovBackground) (β A s : ℝ) (e : LocalEdge P) :=
  ∃ m ≤ bulkKStar β, ∃ (T : TestGroup m) (i j : Fin m),
    T.N = (n:ℝ) ∧ T.t₁ = s ∧ T.L₀ = B.L0 ∧ T.G = 1 ∧ T.C₀ = B.C0 ∧ T.Emax = B.Emax ∧
    T.sim i j ∧ (∀ t ∈ Icc 0 s, T.r i j t = radius e t) ∧
    ∀ l, blockWeight T i j B.T A l ≤ P.blockWeight e.left e.right B.T A l

lemma view_of_groups {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
    {β A₀ : ℝ} (hN3 : 3 ≤ N) (hA₀ : 0 < A₀)
    {G : SimpleGraph (Fin N)}
    (hgroups : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (d : LocalEdge P) {u : ℝ} (hu : 0 ≤ u) (le : u ≤ P.t₁) : View P B β A₀ u d := by
  let i := d.left
  let j := d.right
  have hij : i ≠ j := d.property.1.ne
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G j
  obtain ⟨m, e, TG, _, hm, hmem, hTG0, hTG1, hTGN, hL, hC, hE, hG, hcls, hx, hv, _, _⟩ :=
    hgroups U ⟨i, j, rfl⟩
  have hi : i ∈ U := Finset.mem_union_left _ (by simp [bulkStrongComponent])
  have hj : j ∈ U := Finset.mem_union_right _ (by simp [bulkStrongComponent])
  obtain ⟨a, ha⟩ := (hmem i).1 hi
  obtain ⟨b, hb⟩ := (hmem j).1 hj
  have hsim : TG.sim a b := ⟨by simp [hcls], fun h => hij (ha ▸ hb ▸ congrArg e h)⟩
  have ht1 : TG.t₁ = P.t₁ := hTG1.trans hP.2.2.2.1.symm
  have hs : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hN3TG : 3 ≤ TG.N := hTGN ▸ hN3P
  have hJ : TG.J = Icc 0 P.t₁ := by rw [GroupSystem.J, hTG0, ht1]
  have hx_a (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.x a u = P.x i u := by
    rw [hx _ _ (hTG1 ▸ hu), ha]
  have hx_b (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.x b u = P.x j u := by
    rw [hx _ _ (hTG1 ▸ hu), hb]
  have hv_a (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.v a u = P.v i u := by
    rw [hv _ _ (hTG1 ▸ hu), ha]
  have hv_b (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.v b u = P.v j u := by
    rw [hv _ _ (hTG1 ▸ hu), hb]
  let T := TG.restrictPrefix u hu (le.trans ht1.ge)
  have sub : Icc 0 u ⊆ Icc 0 TG.t₁ := Icc_subset_Icc_right (le.trans ht1.ge)
  have sim : T.sim a b := hsim
  refine ⟨m,hm,T,a,b,hTGN.trans hP.2.2.2.2.1,rfl,hL,hG,hC,hE,sim,?_,?_⟩
  · intro t ht
    change TG.toGroupSystem.r a b t = P.r i j t
    simp only [GroupSystem.r,hx_a t (sub ht),hx_b t (sub ht)]
  exact word_block_agree T.toGroupSystem P a b i j hTGN (fun t ht => hx_a t (sub ht))
    (fun t ht => hx_b t (sub ht)) (fun t ht => hv_a t (sub ht)) (fun t ht => hv_b t (sub ht))
    rfl hP.2.2.1 le hN3TG B.T A₀ B.hT hA₀ sim d.property.2
    (regular d hP.2.2.1 le_rfl).pos

theorem prefix_views (B : ExtendedBackground) (p : LocalTestParams)
    {β γ Cstar Cprobe A : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hCstar : 0 < Cstar) (hCprobe : 0 < Cprobe) (ha : 0 < A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : GroupSystem n, Prefix B p β γ Cstar A Cprobe P →
      ∀ e : LocalEdge P, ∀ u, 0 ≤ u → u ≤ P.t₁ → View P B.toVlasovBackground β A u e := by
  obtain ⟨_,_,_,_,nb,bulk⟩ := proposition_bulk_proof B.toVlasovBackground β γ hβ hβγ hγ
    Cstar hCstar A ha Cprobe hCprobe
  refine ⟨max 3 nb,?_⟩
  rintro n hn P ⟨_,_,S,ω,s,hP,state,sep,probe,tree,arm,_⟩ e u hu le
  obtain ⟨_,groups,_⟩ := bulk n (by omega) S ω s P hP state sep probe tree arm
  exact view_of_groups hP (by omega) ha groups e hu le

def wordBin (T : ℝ) {N : ℝ} (hn : 3 ≤ N) (t : ℝ) : Fin (blockCount N) :=
  ⟨min ⌊t / blockLen T N⌋₊ (blockCount N - 1),by have := one_le_blockCount hn; omega⟩

lemma bin_law {T N : ℝ} (ht : 0 < T) (hn : 3 ≤ N) :
    Measurable (wordBin T hn) ∧ Monotone (wordBin T hn) ∧
    ∀ s ≤ T, ∀ l : Fin (blockCount N), Icc (0:ℝ) s ∩ wordBin T hn ⁻¹' {l} ⊆
      blockTrunc T N s (l.val+1) := by
  have hp := blockLen_pos ht hn
  refine ⟨?_,fun _ _ h => min_le_min (Nat.floor_mono (div_le_div_of_nonneg_right h hp.le)) le_rfl,?_⟩
  · let f : ℕ → Fin (blockCount N) := fun k => ⟨min k (blockCount N - 1),by have := one_le_blockCount hn; omega⟩
    exact (measurable_of_countable f).comp (Nat.measurable_floor.comp (measurable_id.div_const (blockLen T N)))
  rintro s hs l t ⟨mem,h⟩
  change wordBin T hn t = l at h
  subst l
  refine ⟨⟨?_,?_⟩,mem⟩
  · simp only [Nat.add_sub_cancel,wordBin]
    apply (le_div_iff₀ hp).mp
    exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (div_nonneg mem.1 hp.le))
  · simp only [wordBin]
    rcases le_total ⌊t / blockLen T N⌋₊ (blockCount N - 1) with a|a
    · rw [min_eq_left a,Nat.cast_add,Nat.cast_one]
      exact (div_le_iff₀ hp).mp (Nat.lt_floor_add_one _).le
    rw [min_eq_right a,Nat.sub_add_cancel (one_le_blockCount hn),blockCount_mul_blockLen hn]
    exact mem.2.trans hs

def blockList (T A : ℝ) (P : GroupSystem n) (e : LocalEdge P) (l : Fin (blockCount (n:ℝ))) :=
  P.blockWeight e.left e.right T A (l.val+1)

theorem block_secant (B : VlasovBackground) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (hn : 3 ≤ (n:ℝ)) {P Q : GroupSystem n}
    {A s : ℝ}, 0 < A → s ≤ B.T → ∀ e : LocalEdge P, ∀ f : LocalEdge Q,
      View P B β A s e → View Q B β A s f → ∀ l : Fin (blockCount (n:ℝ)),
      (∫⁻ t in Icc (0:ℝ) s ∩ wordBin B.T hn ⁻¹' {l},
        wordKernel 2 n s (radius e) (radius f) t) ≤
      ENNReal.ofReal (C * A * Real.log n * Real.sqrt
        ((P.blockWeight e.left e.right B.T A l.val + blockList B.T A P e l) *
         (Q.blockWeight f.left f.right B.T A l.val + blockList B.T A Q f l))) := by
  obtain ⟨C,hc,law⟩ := lemma_1_3 (bulkKStar β) B.L0 1 B.C0 B.Emax B.hL0 zero_le_one
    (zero_lt_one.trans_le B.hC0) B.hEmax
  refine ⟨C,hc,?_⟩
  rintro n hn P Q A s ha hs e f ⟨m,hm,U,i,j,un,us,ul,ug,uc,ue,u,ur,uw⟩
    ⟨k,hk,V,a,b,vn,vs,vl,vg,vc,ve,v,vr,vw⟩ l
  have h := law m k hm hk U V (un.trans vn.symm) (us.trans vs.symm) ul ug uc ue vl vg vc ve
    B.hT (us.trans_le hs) ha u v (l.val+1) (by omega) (by rw [un]; exact l.isLt)
  rw [Nat.add_sub_cancel,un,us] at h
  let I := blockTrunc B.T n s (l.val+1)
  let F := fun t => secantKernel 2 n (U.r i j t) (V.r a b t)
  have ru : Regular s (U.r i j) := by
    have hJ : U.J = Icc 0 s := by rw [GroupSystem.J,U.ht₀,us]
    have cont := ((U.hx_cont i).sub (U.hx_cont j)).norm
    unfold GroupSystem.J at hJ
    rw [hJ] at cont
    exact ⟨cont,fun t ht => U.hsep _ _ u.1 u.2 t (hJ.symm ▸ ht)⟩
  have rv : Regular s (V.r a b) := by
    have hJ : V.J = Icc 0 s := by rw [GroupSystem.J,V.ht₀,vs]
    have cont := ((V.hx_cont a).sub (V.hx_cont b)).norm
    unfold GroupSystem.J at hJ
    rw [hJ] at cont
    exact ⟨cont,fun t ht => V.hsep _ _ v.1 v.2 t (hJ.symm ▸ ht)⟩
  have np : 0 < (n:ℝ) := by linarith
  have ig : IntegrableOn F I := ((Repeat.continuous np ru rv 2).integrableOn_compact
    isCompact_Icc).mono_set (blockTrunc_subset_Icc ..)
  have nn : 0 ≤ᵐ[volume.restrict I] F := by
    filter_upwards [ae_restrict_mem (μ:=volume) (blockTrunc_measurableSet B.T n s (l.val+1))] with t ht
    have ht' := blockTrunc_subset_Icc _ _ _ _ ht
    unfold F secantKernel
    positivity [ru.pos t ht',rv.pos t ht']
  refine (lintegral_mono_set ((bin_law B.hT hn).2.2 s hs l)).trans ?_
  have eq : (∫⁻ t in I, wordKernel 2 n s (radius e) (radius f) t) = ENNReal.ofReal (∫ t in I, F t) := by
    rw [ofReal_integral_eq_lintegral_ofReal ig nn]
    apply setLIntegral_congr_fun (blockTrunc_measurableSet ..)
    intro t ht
    have ht' := blockTrunc_subset_Icc _ _ _ _ ht
    simp only [wordKernel,indicator_of_mem ht',F,ur t ht',vr t ht']
  apply eq.trans_le
  apply ENNReal.ofReal_le_ofReal
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity [log_pos_of_three_le hn])
  apply Real.sqrt_le_sqrt
  have su := add_le_add (uw l.val) (uw (l.val+1))
  have sv := add_le_add (vw l.val) (vw (l.val+1))
  exact mul_le_mul su sv (add_nonneg (blockWeight_nonneg V v B.hT ha _) (blockWeight_nonneg V v B.hT ha _))
    ((add_nonneg (blockWeight_nonneg U u B.hT ha _) (blockWeight_nonneg U u B.hT ha _)).trans su)

end
end CoulombR3.Section3


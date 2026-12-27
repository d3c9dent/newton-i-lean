import CoulombR3.Section2.RepeatPhysical
import CoulombR3.Section2.SyncEndpoint
import CoulombR3.Section3.WordsIntegral
open MeasureTheory Set SimpleGraph CoulombR3.Section2 CoulombR3.Section1
open scoped Classical ENNReal
namespace CoulombR3.Section3
open Sync
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type} [Fintype V] {G : SimpleGraph V}

open Repeat
def wordKernel (K N s : ℝ) (r q : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (Icc 0 s).indicator (fun u => ENNReal.ofReal (secantKernel K N (r u) (q u))) t

lemma minimum_cost {N K s : ℝ} {r q : ℝ → ℝ} (hn : 0 < N) (hk : 0 ≤ K) (hs : 0 ≤ s)
    (hr : Regular s r) (hq : Regular s q) :
    Measurable (wordKernel K N s r q) ∧
    ∃ z ∈ Icc 0 s, (∫⁻ t in Icc (0:ℝ) s, ENNReal.ofReal |t-z| * wordKernel K N s r q t) =
      ENNReal.ofReal (cost K N s r q) := by
  let k := fun t => secantKernel K N (r t) (q t)
  have ck : ContinuousOn k (Icc 0 s) := Repeat.continuous hn hr hq K
  have kn (t) (ht : t ∈ Icc 0 s) : 0 ≤ k t := by
    unfold k secantKernel
    positivity [hr.pos t ht,hq.pos t ht]
  have ig (z : ℝ) : IntegrableOn (fun t => |t-z| * k t) (Icc 0 s) :=
    (((continuous_id.sub continuous_const).abs.continuousOn).mul ck).integrableOn_compact isCompact_Icc
  have cm : ContinuousOn (moment K N s r q) (Icc 0 s) := by
    apply continuousOn_of_dominated (bound:=fun t => s * k t)
      (fun z _ => (ig z).aestronglyMeasurable) _
      ((continuousOn_const.mul ck).integrableOn_compact isCompact_Icc)
    · exact Filter.Eventually.of_forall fun t => by fun_prop
    intro z hz
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=s))] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (kn t ht))]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [ht.1,hz.2],by linarith [ht.2,hz.1]⟩) (kn t ht)
  obtain ⟨z,hz,mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs) cm
  have eq : cost K N s r q = moment K N s r q z := by
    refine le_antisymm (cost_le hn hk hr hq z) (le_ciInf fun y => ?_)
    let x := max 0 (min y s)
    have hx : x ∈ Icc 0 s := ⟨le_max_left ..,max_le hs (min_le_right ..)⟩
    apply le_trans (mn hx)
    apply setIntegral_mono_on (ig x) (ig y) measurableSet_Icc
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (kn t ht)
    unfold x
    rw [abs_le]
    constructor <;> cases le_total y 0 <;> cases le_total y s <;>
      simp_all only [max_def,min_def] <;> split_ifs <;> linarith [ht.1,ht.2,le_abs_self (t-y),neg_le_abs (t-y)]
  refine ⟨?_,z,hz,?_⟩
  · have eqk : wordKernel K N s r q = (Icc 0 s).piecewise (ENNReal.ofReal ∘ k) 0 := by
      ext t; by_cases h : t ∈ Icc 0 s <;> simp [wordKernel,h,k]
    rw [eqk]
    exact (ENNReal.continuous_ofReal.comp_continuousOn ck).measurable_piecewise
      continuous_zero.continuousOn measurableSet_Icc
  rw [eq,moment,ofReal_integral_eq_lintegral_ofReal (ig z)]
  · apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [wordKernel,indicator_of_mem ht,ENNReal.ofReal_mul (abs_nonneg _),k]
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=s))] with t ht
  exact mul_nonneg (abs_nonneg _) (kn t ht)

variable {n : ℕ} {P Q : GroupSystem n}

lemma prefix_info {B : ExtendedBackground} {p : LocalTestParams} {β γ C A c : ℝ}
    (hp : Prefix B p β γ C A c P) :
    P.cls = (fun _ => 0) ∧ P.t₀ = 0 ∧ 0 ≤ P.t₁ ∧ P.t₁ ≤ B.T := by
  obtain ⟨_,_,_,_,s,⟨h,t,z,j,_,_,cl,_⟩,_⟩ := hp
  exact ⟨cl,z,j.symm ▸ h,j.symm ▸ t⟩

def WordMoments (G : SimpleGraph V) (reg : Set (Sym2 V)) (N σ s C : ℝ)
    (k : Sym2 V → ℝ → ℝ≥0∞) :=
  IsMatching (fun e f : Sym2 V => e ≠ f ∧ ∃ v : V, v ∈ e ∧ v ∈ f) (G.edgeSet \ reg) ∧
  (∀ e, Measurable (k e)) ∧ ∃ z : Sym2 V → ℝ, ∀ e ∈ G.edgeSet,
    z e ∈ Icc 0 s ∧ (e ∈ reg → ENNReal.ofReal (N^σ) * edgeMoment k z s e ≤ ENNReal.ofReal C) ∧
      edgeMoment k z s e ≤ ENNReal.ofReal C

theorem prefix_moments (B : ExtendedBackground) (p : LocalTestParams)
    {β γ Cstar Cprobe K : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hCstar : 0 < Cstar) (hCprobe : 0 < Cprobe) (hk : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 < A → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ Cstar A Cprobe P)
      (hq : Prefix B p β γ Cstar A Cprobe Q),
      let s := min P.t₁ Q.t₁
      let r := fun e => radius (labels hn (prefix_info hp).1 e)
      let q := fun e => radius (labels hn (prefix_info hq).1 e)
      let σ := p.chi/5
      let reg := {e | cost K (n:ℝ) s (r e) (q e) ≤ (n:ℝ)^(-σ)}
      WordMoments ⊤ reg n σ s C (fun e => wordKernel K n s (r e) (q e)) := by
  obtain ⟨C,_,bound⟩ := lemma_2_4_repeat_physical B p hβ hβγ hγ hCstar hCprobe hk
  refine ⟨max 1 C,le_max_left ..,fun A ha => ?_⟩
  obtain ⟨n₀,b⟩ := bound A ha
  refine ⟨n₀,?_⟩
  intro n h hn P Q hp hq s r q σ reg
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨M,matchM,bd⟩ := b n h P Q hp hq
  let f := labels hn (prefix_info hp).1
  let g := labels hn (prefix_info hq).1
  have eq (e) (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) :
      s((f e).left,(f e).right) = e := labels_spec _ _ _ (by simpa using he)
  have both (e) (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) :
      cost K n s (r e) (q e) ≤ C ∧ (e ∉ reg → f e ∈ M) := by
    have t : s((g e).left,(g e).right) = e := labels_spec _ _ _ (by simpa using he)
    rcases Sym2.eq_iff.mp ((eq e he).trans t.symm) with ⟨l,u⟩|⟨l,u⟩
    · obtain ⟨v,m⟩ := bd (f e) (g e) l u
      exact ⟨v,fun h => by
        by_contra out
        apply h
        change cost K n s (r e) (q e) ≤ (n:ℝ)^(-(p.chi/5))
        rw [show -p.chi / 5 = -(p.chi/5) by ring] at m
        exact m out⟩
    have lt : (f e).left < (f e).right := (f e).property.1
    rw [l,u] at lt
    exact False.elim ((g e).property.1.not_gt lt)
  have mm (e) := minimum_cost np hk (le_min (prefix_info hp).2.2.1 (prefix_info hq).2.2.1)
    (regular (f e) (prefix_info hp).2.1 (min_le_left ..))
    (regular (g e) (prefix_info hq).2.1 (min_le_right ..))
  choose z hz costeq using fun e => (mm e).2
  refine ⟨?_,fun e => (mm e).1,z,?_⟩
  · rintro e ⟨he,ne⟩ d ⟨hd,nd⟩ ⟨neq,v,ve,vd⟩
    apply matchM _ ((both e he).2 ne) _ ((both d hd).2 nd)
    constructor
    · intro a; rw [← eq e he,← eq d hd,a] at neq; exact neq rfl
    rw [← eq e he] at ve
    rw [← eq d hd] at vd
    simp only [Sym2.mem_iff] at ve vd
    grind
  intro e he
  refine ⟨hz e,?_,?_⟩
  · intro re
    change cost K n s (r e) (q e) ≤ (n:ℝ)^(-σ) at re
    unfold edgeMoment
    rw [costeq e,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans (mul_le_mul_of_nonneg_left re (by positivity))
    rw [← Real.rpow_add np,add_neg_cancel,Real.rpow_zero]
    exact le_max_left ..
  unfold edgeMoment
  rw [costeq e]
  exact ENNReal.ofReal_le_ofReal ((both e he).1.trans (le_max_right ..))

end
end CoulombR3.Section3



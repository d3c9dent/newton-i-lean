import CoulombR3.Section3.DiagonalFibre
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter

lemma kernel_mass {s N : ℝ} {r q : ℝ → ℝ} (hn : 0 < N)
    (hr : Regular s r) (hq : Regular s q) :
    (∫⁻ t in Icc 0 s, wordKernel 2 N s r q t) ≤
    ENNReal.ofReal (4*(mass N r (Icc 0 s) + mass N q (Icc 0 s))) := by
  let k := fun t => secantKernel 2 N (r t) (q t)
  have ck : ContinuousOn k (Icc 0 s) := Repeat.continuous hn hr hq 2
  have kn (t) (ht : t ∈ Icc 0 s) : 0 ≤ k t := by
    unfold k secantKernel
    positivity [hr.pos t ht,hq.pos t ht]
  have eq : (∫⁻ t in Icc 0 s, wordKernel 2 N s r q t) =
      ENNReal.ofReal (∫ t in Icc 0 s, k t) := by
    rw [ofReal_integral_eq_lintegral_ofReal (ck.integrableOn_compact isCompact_Icc)]
    · exact setLIntegral_congr_fun measurableSet_Icc (fun t h => indicator_of_mem h _)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=s))] with t ht
    exact kn t ht
  have int {f : ℝ → ℝ} (hf : Regular s f) :
      IntegrableOn (fun t => (N*f t^3)⁻¹) (Icc 0 s) := by
    have h : ContinuousOn (fun t => (N*f t^3)⁻¹) (Icc 0 s) :=
      (continuousOn_const.mul (hf.cont.pow 3)).inv₀ fun t ht =>
        (mul_pos hn (pow_pos (hf.pos t ht) 3)).ne'
    exact h.integrableOn_compact isCompact_Icc
  rw [eq]
  apply ENNReal.ofReal_le_ofReal
  unfold mass
  rw [← integral_add (int hr) (int hq),← integral_const_mul]
  apply setIntegral_mono_on (ck.integrableOn_compact isCompact_Icc)
    (((int hr).add (int hq)).const_mul 4) measurableSet_Icc
  intro t ht
  simpa [k,show (2:ℝ)*2 = 4 by norm_num] using
    (Repeat.young hn (by norm_num : (0:ℝ) ≤ 2) (hr.pos t ht) (hq.pos t ht) zero_lt_one le_rfl)

theorem pair_mass (B : ExtendedBackground) (p : LocalTestParams)
    {β γ C A c : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hC : 0 < C) (hc : 0 < c) (ha : 0 < A) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (P Q : GroupSystem n), Prefix B p β γ C A c P → Prefix B p β γ C A c Q →
      ∀ (e : LocalEdge P) (f : LocalEdge Q),
        e.initialScale ≤ (n:ℝ)^(-(1/3:ℝ)+p.nu) → f.initialScale ≤ (n:ℝ)^(-(1/3:ℝ)+p.nu) →
        let s := min P.t₁ Q.t₁
        (∫⁻ t in Icc 0 s, wordKernel 2 n s (radius e) (radius f) t) ≤
          ENNReal.ofReal (U * (n:ℝ)^(3*p.nu)) := by
  obtain ⟨ε,_,localLaw⟩ := local_common B hβ hβγ hγ hC ha hc
  obtain ⟨D,d,dp,_,n0,law⟩ := localLaw p
  refine ⟨8*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n0,eventually_ge_atTop 3] with n nn n3
  have bound (P : GroupSystem n) (hp : Prefix B p β γ C A c P) (e : LocalEdge P)
      (h : e.initialScale ≤ (n:ℝ)^(-(1/3:ℝ)+p.nu)) (s : ℝ) (hs : s ≤ P.t₁) :
      mass n (radius e) (Icc 0 s) ≤ D * (n:ℝ)^(3*p.nu) := by
    obtain ⟨Ω,inst,S,ω,t,sys,state,sep,probe,tree,arm,prod,test⟩ := hp
    obtain ⟨out⟩ := law nn sys state sep probe tree arm prod test
    have eq := sys.2.2.2.2.1
    rw [← eq] at h ⊢
    have z := sys.2.2.1
    exact (mass_mono e z (Icc_subset_Icc_right hs)).trans
      ((mass_weak e z B.hTbar).trans (out.fusion e h).2.2.2.1)
  intro P Q hp hq e f h g s
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (kernel_mass np (regular e (prefix_info hp).2.1 (min_le_left ..))
    (regular f (prefix_info hq).2.1 (min_le_right ..))).trans
  apply ENNReal.ofReal_le_ofReal
  linarith only [bound P hp e h s (min_le_left ..),bound Q hq f g s (min_le_right ..)]

end
end CoulombR3.Section3.Diagonal

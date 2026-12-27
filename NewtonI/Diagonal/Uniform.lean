import NewtonI.Diagonal.Bags
import NewtonI.Diagonal.Regular
import NewtonI.Physical.Local
import NewtonI.Local.FuseScale
import NewtonI.Repeat.Peak
import NewtonI.Weights.Blocks

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
set_option maxRecDepth 3600
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k Lmass A₀ Cdagger ε : ℝ} {l : PairId A.n}

def joinedW (e : PairId A.n) := Real.sqrt (R.eventW e * S.eventW e)

lemma joinedW_nn (e : PairId A.n) : 0 ≤ R.joinedW S e := Real.sqrt_nonneg _

lemma mass_joined
    (s : R.Stopped) (s' : S.Stopped) (a : R.traceSize) (a' : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀) (hk : 0 ≤ k)
    (hA0 : A₀ = R.P.a.A₀)
    (hcmp : k * (R.secantC S * (1+Cdagger)) ≤ 2 * Lmass)
    (hwt : ∀ l, ¬ l.IsDiag →
      ¬ R.P.tiny (R.label l) ∧ ¬ S.P.tiny (S.label l) ∧
        R.eventW l ≤ R.N^(2*ε) ∧ S.eventW l ≤ S.N^(2*ε))
    (hC : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexp' : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hN : R.N = S.N)
    (e : PairId A.n) :
    (∫⁻ t in Icc (0:ℝ) (R.commonTime S), R.diagKernel S k e t) ≤
      ENNReal.ofReal (2 * (Lmass * A₀ * Real.log R.N) * R.joinedW S e) := by
  by_cases hd : e.IsDiag
  · simp [diagKernel, hd]
  · obtain ⟨hb, hb', hw, hv⟩ := hwt e hd
    have h := R.diag_mass S (ε := ε) s s' a a' hz hk e hd hb hb' hw hv
      hC hdfR hdfS hexp hexp' hN
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hwj : 0 ≤ R.joinedW S e := R.joinedW_nn S e
    have hZ : R.Z = A₀ * Real.log R.N := by simp [Z, hA0]
    have hlog : 0 ≤ Real.log R.N := Real.log_nonneg R.one
    have hA0nn : 0 ≤ A₀ := by rw [hA0]; exact R.P.a.cost.le
    have hcost : k * (R.secantC S * (1 + Cdagger) * R.Z) ≤
        2 * (Lmass * A₀ * Real.log R.N) := by
      rw [hZ]
      have := mul_le_mul_of_nonneg_right hcmp (mul_nonneg hA0nn hlog)
      convert this using 1 <;> ring
    have := mul_le_mul_of_nonneg_right hcost hwj
    simpa [joinedW, mul_assoc, mul_left_comm, mul_comm] using this

lemma D_int_le_star (e : Edge A.n) :
    (∫ t in R.P.J, (R.G.path e).D t) ≤ R.G.star e := by
  have h := (R.G.path e).D_mass
  have hnn : 0 ≤ (R.G.path e).m / ((R.G.path e).r 0 ^ 2 * (R.G.path e).Q) := by
    have hp := (R.G.path e).rad 0 (R.G.path e).zero
    have hq := (R.G.path e).QQ
    have hm : 0 ≤ (R.G.path e).m := (R.G.path e).mm.le
    positivity
  have hi : (∫ t in R.P.J, (R.G.path e).D t) =
      ∫ t in (0:ℝ)..R.P.s, (R.G.path e).D t := by
    rw [Prefix.J, intervalIntegral.integral_of_le R.P.origin, ← integral_Icc_eq_integral_Ioc]
  have hs : (R.G.path e).s = R.P.s := rfl
  rw [hi]
  change (∫ t in (0:ℝ)..R.P.s, (R.G.path e).D t) ≤ (R.G.path e).dStar.mass
  rw [h, hs]
  linarith

lemma joint_mass (s : R.Stopped) (s' : S.Stopped)
    (hk : 0 ≤ k) (hd : ¬ l.IsDiag) {ν' : ℝ}
    (hf : R.G.fuse R.L (R.label l)) (hg : S.G.fuse S.L (S.label l))
    (hQR : R.G.Q (R.label l) ≤ R.N^(-(1/3:ℝ)+ν'))
    (hQS : S.G.Q (S.label l) ≤ S.N^(-(1/3:ℝ)+ν')) :
    (∫⁻ t in R.commonSet S, R.diagKernel S k l t) ≤
      ENNReal.ofReal (k * 4 *
        (R.N^(3*ν') * R.K^3 + S.N^(3*ν') * S.K^3)) := by
  have hR := R.G.star_of_listed R.L (R.sizes s) s.tests hf hQR
  have hS := S.G.star_of_listed S.L (S.sizes s') s'.tests hg hQS
  have hi : IntegrableOn (R.bare S l) (R.commonSet S) volume :=
    (R.bare_cont S l).integrableOn_Icc (μ := volume)
  have heq :
      (∫⁻ t in R.commonSet S, R.diagKernel S k l t) =
        ENNReal.ofReal (k * ∫ t in R.commonSet S, R.bare S l t) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul k)]
    · refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      simp [diagKernel, hd, R.word_eval S k l ht]
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      exact mul_nonneg hk (R.bare_nn S l t)
  rw [heq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hDR : IntegrableOn (fun t => (R.G.path (R.label l)).D t) (R.commonSet S) volume :=
    ((R.G.path (R.label l)).cD.mono (R.common_left S)).integrableOn_Icc (μ := volume)
  have hDS : IntegrableOn (fun t => (S.G.path (S.label l)).D t) (R.commonSet S) volume :=
    ((S.G.path (S.label l)).cD.mono (R.common_right S)).integrableOn_Icc (μ := volume)
  have hker : (∫ t in R.commonSet S, R.bare S l t) ≤
      4 * ((∫ t in R.commonSet S, (R.G.path (R.label l)).D t) +
        ∫ t in R.commonSet S, (S.G.path (S.label l)).D t) := by
    apply (setIntegral_mono_on hi ((hDR.add hDS).const_mul 4) measurableSet_Icc
      (fun t ht => R.kernel_D S (R.label l) (S.label l) ht)).trans_eq
    rw [integral_const_mul]
    congr 1
    exact integral_add hDR hDS
  have hDRle : (∫ t in R.commonSet S, (R.G.path (R.label l)).D t) ≤
      ∫ t in R.P.J, (R.G.path (R.label l)).D t :=
    setIntegral_mono_set ((R.G.path (R.label l)).cD.integrableOn_Icc (μ := volume))
      ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun t ht => (R.G.path (R.label l)).D_nn ht))
      (R.common_left S).eventuallySubset
  have hDSle : (∫ t in R.commonSet S, (S.G.path (S.label l)).D t) ≤
      ∫ t in S.P.J, (S.G.path (S.label l)).D t :=
    setIntegral_mono_set ((S.G.path (S.label l)).cD.integrableOn_Icc (μ := volume))
      ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun t ht => (S.G.path (S.label l)).D_nn ht))
      (R.common_right S).eventuallySubset
  have hsR : R.G.star (R.label l) ≤ R.N^(3*ν') * R.K^3 := hR
  have hsS : S.G.star (S.label l) ≤ S.N^(3*ν') * S.K^3 := hS
  have hsum := (mul_le_mul_of_nonneg_left (add_le_add hsR hsS) (by norm_num : (0:ℝ) ≤ 4))
  have hint : (∫ t in R.commonSet S, R.bare S l t) ≤
      4 * (R.N^(3*ν') * R.K^3 + S.N^(3*ν') * S.K^3) :=
    (hker.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hDRle.trans (R.D_int_le_star _))
        (hDSle.trans (S.D_int_le_star _))) (by norm_num))).trans hsum
  convert mul_le_mul_of_nonneg_left hint hk using 1
  ring

end
end NewtonI.Physical.Trial

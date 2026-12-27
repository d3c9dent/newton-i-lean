import NewtonI.Series.Summation
import NewtonI.Repeat.Minimum

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {C c B α ξ : ℝ}

abbrev seed (e : Edge A.n) := Binary.select e.l e.r R.P.x
abbrev Ω (e : Edge A.n) := A.Ω (R.seed e)
abbrev load (e f : Edge A.n) (t : ℝ) := R.Ω e t ^ 2 * (R.G.path f).D t

lemma omega_bounds (hb : R.P.tiny e) :
    ContinuousOn (R.Ω e) A.I ∧ ∀ t ∈ A.I, 1 ≤ R.Ω e t ∧ R.Ω e t ≤ A.b^profilePower A := by
  obtain ⟨P,h,_,_⟩ := A.profile (R.P.valid R.init hb) (le_refl (0:ℝ))
  rw [Ω,seed,← h]
  exact ⟨P.cont,fun t ht => ⟨P.lower t ht,P.upper t ht⟩⟩

lemma load_cont (hb : R.P.tiny e) (f : Edge A.n) : ContinuousOn (R.load e f) R.P.J :=
  (((R.omega_bounds hb).1.mono (Icc_subset_Icc_right R.P.duration)).pow 2).mul (R.G.path f).cD
lemma load_pos (e f : Edge A.n) (ht : t ∈ R.P.J) : 0 ≤ R.load e f t :=
  mul_nonneg (sq_nonneg _) ((R.G.path f).D_nn ht)

lemma omega_in (hb : R.P.tiny e) (ha : e.Adj f) (t : ℝ) : R.Ω e t^2 ≤ (R.G.extra f).B t := by
  let i : R.P.profileIndex f := ⟨e,R.P.adjacent_iff.mpr ⟨ha.symm,hb⟩⟩
  have h : R.Ω e = (R.P.profile R.init f i).Ω := (R.P.profile_eq R.init f i).symm
  rw [h]
  exact Finset.single_le_sum (f:=fun j => (R.P.profile R.init f j).Ω t ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_attach _ i)

lemma load_rate (hb : R.P.tiny e) (ha : e.Adj f) (ht : t ∈ R.P.J) :
    R.load e f t ≤ (R.G.path f).Z * (R.G.extra f).ω.f t := by
  let P := R.G.path f
  let E := R.G.extra f
  have hi : R.load e f t ≤ E.B t * P.D t :=
    mul_le_mul_of_nonneg_right (R.omega_in hb ha t) (P.D_nn ht)
  apply hi.trans
  rw [mul_comm P.Z]
  exact (div_le_iff₀ P.ZZ).mp (le_add_of_nonneg_left (mul_nonneg E.pos.le (P.raw.nonneg _ ht)))

lemma load_mass (hb : R.P.tiny e) (ha : e.Adj f) :
    (∫ t in (0:ℝ)..R.P.s, R.load e f t) ≤ R.P.a.A₀*Real.log R.N*R.G.w f := by
  let P := R.G.path f
  let E := R.G.extra f
  have hh := E.ω.cont.intervalIntegrable_of_Icc (μ:=volume) P.origin
  apply (intervalIntegral.integral_mono_on R.P.origin
    ((R.load_cont hb f).intervalIntegrable_of_Icc R.P.origin) (hh.const_mul P.Z)
    (fun _ ht => R.load_rate hb ha ht)).trans
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (E.ω.pos_le P.origin P.dd) P.ZZ.le

end
end NewtonI.Physical.Trial

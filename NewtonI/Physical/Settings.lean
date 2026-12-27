import NewtonI.Physical.Growth
import NewtonI.Passage.Parameters

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

open CoulombR3.Section2 Prefix Passage Local

/-- Parameters for one of the listed local tests. K is computed from β.
D is the exponent C_f d_f, not the depth cutoff exponent itself. -/
structure Settings where
  test : LocalTestParams
  γ : ℝ
  C₁ : ℝ
  κ : ℝ
  c : ℝ
  df : ℝ
  D : ℝ
  hg : 0 < γ
  small : γ < test.a/100
  cost : 0 < C₁
  hk : 0 < κ
  hc : 4*κ < c
  hf : 0 < df
  shallow : df ≤ κ
  deep : D ≤ κ

namespace Settings
variable (q : Settings) {n p p₁ : ℕ} {T H M L : ℝ} {a : Arc.Parameters}
abbrev β := q.γ/2
abbrev K := ⌈4/q.β⌉₊
abbrev b (n : ℕ) := (n:ℝ)^q.κ
abbrev F (n : ℕ) := (n:ℝ)^q.β
abbrev δ (n : ℕ) := (n:ℝ)^(-q.test.rho/3)
abbrev e (n : ℕ) := (n:ℝ)^(-(1/2:ℝ)+q.test.lamStar)
abbrev M₀ (T : ℝ) (n : ℕ) := allowance n q.γ q.C₁ T
def power (p : ℕ) := 2*p+40
abbrev C (p n : ℕ) := q.b n ^ power p
lemma bp : 0 < q.β := half_pos q.hg
lemma β_le : q.β ≤ q.test.a/100 := (half_le_self q.hg.le).trans q.small.le
lemma γ_le : q.γ < q.test.rho/12 := by
  have h := q.small
  unfold LocalTestParams.a at h
  linarith [q.hg]
lemma K_large : 2 < q.β * q.K := by
  have h : 4/q.β ≤ (q.K:ℝ) := Nat.le_ceil _
  linarith [(div_le_iff₀ q.bp).mp h]

structure Fits (p p₁ : ℕ) : Prop where
  impulse : 100*q.κ < q.test.rho/12
  exponent : 13*(q.κ * (power p:ℝ)) < q.test.chi
  tube : q.κ * ((5*p₁:ℕ):ℝ) < 1/6-q.test.lamStar

structure Ready (T H M L : ℝ) (a : Arc.Parameters) (p p₁ n : ℕ) : Prop where
  sample : 3 ≤ (n:ℝ)
  tree : (n:ℝ)^2 < (q.F n/2)^q.K
  costs : Costs q.test n (q.b n) (q.M₀ T n) q.K
  arc : viable T H (2*M) q.test.rho q.κ n
  sizes : Edges.Count q.test n ∧ Real.log n ≤ (n:ℝ)^q.test.nu ∧
    4 ≤ (n:ℝ)^q.test.nu ∧ 200 ≤ (n:ℝ)^q.test.chi
  common : Edges.common (q.C p n) ≤ (n:ℝ)^q.test.chi
  fuse : q.b n ≤ (n:ℝ)^q.test.nu
  tube : q.e n / Pair.scale n ≤ Tube.thickness (q.b n) p₁ 5
  geom : 120 ≤ q.C p n
  time : 2 ≤ q.C p n*T
  passage : 2*((6+2*H)*(2*M))*q.b n ≤ q.C p n
  binary : binaryC L*q.b n^10*q.b n^20 ≤ q.C p n
  block : (blockLen T n)⁻¹ ≤ q.C p n
  log : Real.log n ≤ q.C p n
  cost : (a.A₀*Real.log n)⁻¹ ≤ q.C p n
  back : a.a⁻¹ ≤ q.C p n

lemma tree_eventual : ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 < (q.F n/2)^q.K := by
  have hd := sub_pos.mpr q.K_large
  have h := ((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop ((2:ℝ)^q.K))
  filter_upwards [h,eventually_gt_atTop 0] with n hn hp
  have h' : 0 < (n:ℝ) := by positivity
  change (2:ℝ)^q.K < (n:ℝ)^(q.β * q.K-2) at hn
  rw [Real.rpow_sub h',Real.rpow_two,Real.rpow_mul_natCast h'.le,lt_div_iff₀ (by positivity)] at hn
  rw [F,div_pow,lt_div_iff₀ (by positivity),mul_comm]
  exact hn

lemma C_eq (p n : ℕ) : q.C p n = (n:ℝ)^(q.κ*(power p:ℝ)) := by
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg n)]

lemma tube_bound (hs : q.Fits p p₁) (hn : 1 ≤ (n:ℝ)) :
    q.e n / Pair.scale n ≤ Tube.thickness (q.b n) p₁ 5 := by
  have hp := zero_lt_one.trans_le hn
  rw [e,Pair.scale,← Real.rpow_sub hp,Tube.thickness,b,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_neg hp.le]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hs.tube])

lemma kappa_nu (hs : q.Fits p p₁) : q.κ ≤ q.test.nu := by
  have h := hs.exponent
  unfold LocalTestParams.chi at h
  have hu : 1 ≤ (power p:ℝ) := by exact_mod_cast (show 1 ≤ power p by unfold power; omega)
  linarith [q.hk,le_mul_of_one_le_right q.hk.le hu]
end Settings

end
end NewtonI.Physical

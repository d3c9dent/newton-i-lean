import NewtonI.Fan.Catalog
import NewtonI.Fan.Scales

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix Occupation Net
open scoped Classical
set_option maxRecDepth 3800
variable {A : Cover.Family} {B : NewtonExtended} {q : Settings} {n : ℕ} {t u p d U C D G L r b s : ℝ}

universe v
variable {Ω : Type v} [MeasurableSpace Ω]
  {S : NewtonSample B.toNewtonBackground n Ω} {ω : Ω}

def test (e : Entry B n) (a : FanCandidate n) : Set (a.walk.sampleLabels → PhasePoint) :=
  if e.valid a then a.walk.pull_hitTest B.toNewtonBackground e.time (fanScale n) e.left e.right
  else ∅

lemma test_meas (e : Entry B n) (a : FanCandidate n) : MeasurableSet (test e a) := by
  unfold test
  split
  · exact a.walk.pull_measurableSet_hitTest _ e.htime.1 e.htime.2
      e.hl.continuous.continuousOn e.hr.continuous.continuousOn
  · exact MeasurableSet.empty

def Expected (B : NewtonExtended) (n : ℕ) : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (S : NewtonSample B.toNewtonBackground n Ω)
    (e : Entry B n), (∑ a : FanCandidate n, S.P.real
      ((fun ω (i : a.walk.sampleLabels) => S.Z i.1 ω) ⁻¹' (test e a))) ≤
      (n:ℝ)^(-(1/80:ℝ))

lemma expected_eventual (B : NewtonExtended) : ∀ᶠ n : ℕ in atTop, Expected.{v} B n := by
  obtain ⟨n₀,_,h⟩ := pull_fan_ordered_expectation_bound.{v} 2 (by norm_num)
  filter_upwards [fit_eventual B,level_eventual,eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop n₀)] with n a hl hn hn₀
  intro Ω _ S e
  apply h n hn₀ S e.htime.1 e.htime.2 e.hl.continuous.continuousOn e.hr.continuous.continuousOn e.valid
  intro w hw
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hb : 0 ≤ fanScale n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply (word B hn a.field S e w.walk hw).trans
  apply (mul_le_mul_of_nonneg_left (path_gain hp a hl w.walk.hn.2) (pow_nonneg hb _)).trans_eq
  ring

def accepts (e : Entry B n) (a : FanCandidate n) (z : Fin n → PhasePoint) :=
  (fun i : a.walk.sampleLabels => z i.1) ∈ test e a

def EmptyTuple (K : ℕ) (e : Entry B n) (z : Fin n → PhasePoint) :=
  ¬ ∃ f : Fin (fanCount80 K) → FanCandidate n,
    Pairwise (fun i j => Disjoint (f i).walk.sampleLabels (f j).walk.sampleLabels) ∧
      ∀ i, accepts e (f i) z

theorem counting (hn : 1 ≤ (n:ℝ)) (he : Expected.{v} B n)
    (S : NewtonSample B.toNewtonBackground n Ω) {K : ℕ} {ι : Type*} [Fintype ι]
    (entries : ι → Entry B n) (hc : (Fintype.card ι:ℝ) ≤ (n:ℝ)^(K:ℝ)) :
    High S.P ((n:ℝ)^(-(2:ℝ))) (fun ω => ∀ i, EmptyTuple K (entries i) (fun j => S.Z j ω)) := by
  let := S.hP
  let bad := {ω | ∃ (i : ι) (f : Fin (fanCount80 K) → FanCandidate n),
    Pairwise (fun a b => Disjoint (f a).walk.sampleLabels (f b).walk.sampleLabels) ∧
      ∀ k, accepts (entries i) (f k) (fun j => S.Z j ω)}
  have hh : MeasurableSet bad ∧ S.P.real bad ≤ (n:ℝ)^(-(2:ℝ)) :=
    fan_disjoint_path_bad_event K hn hc S.hZ_iIndep S.hZ_meas
      (fun a : FanCandidate n => a.walk.sampleLabels) (fun i => test (entries i))
      (fun i => test_meas (entries i)) (fun i => he S (entries i))
  refine ⟨badᶜ,hh.1.compl,?_,?_⟩
  · rw [probReal_compl_eq_one_sub hh.1]
    exact sub_le_sub_left hh.2 _
  · rintro ω ho i ⟨f,hf,ha⟩
    exact ho ⟨i,f,hf,ha⟩


end
end NewtonI.Fan

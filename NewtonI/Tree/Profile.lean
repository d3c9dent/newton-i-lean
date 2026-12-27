import NewtonI.Tree.Touches

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
variable {e f : Edge A.n} {t : ℝ}
open Weights

variable {P₀ : Trial A} {v₀ : PairId A.n → ℝ} {t₁ : H.verts → ℝ}
open Physical.Prefix

lemma bonus_formula (P : Trial A) (e : Edge A.n) (t : ℝ) :
    (P.G.extra e).B t = ∑ f ∈ P.P.adjacentBinary e, (A.Ω (P.seed f) t)^2 := by
  change (∑ f ∈ (P.P.adjacentBinary e).attach, (P.P.profile P.init e f).Ω t ^ 2) = _
  simp only [P.P.profile_eq]
  exact Finset.sum_attach _ (fun f => (A.Ω (P.seed f) t)^2)

lemma bonus_cont (P : Trial A) (e : Edge A.n) : ContinuousOn (P.G.extra e).B A.I := by
  change ContinuousOn (fun t => ∑ f ∈ (P.P.adjacentBinary e).attach,
    (P.P.profile P.init e f).Ω t ^ 2) A.I
  exact continuousOn_finsetSum _ (fun i _ => (P.P.profile P.init e i).cont.pow _)

def bonus (P : Trial A) (e : Edge A.n) (t : ℝ) :=
  (Ioc 0 A.T).indicator (fun u => 16 * (P.G.extra e).B u) t

lemma bonus_nn (P : Trial A) (e : Edge A.n) (t : ℝ) : 0 ≤ (P.G.extra e).B t := by
  rw [bonus_formula];exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma bonus_meas (P : Trial A) (e : Edge A.n) : Measurable (bonus P e) := by
  have h : ContinuousOn (fun t => 16 * (P.G.extra e).B t) (Ioc 0 A.T) :=
    continuousOn_const.mul ((bonus_cont P e).mono Ioc_subset_Icc_self)
  have a := h.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioc
  convert a using 1
  ext1 t
  by_cases ht : t ∈ Ioc 0 A.T <;> simp [bonus,ht]

lemma profile_fee (P : Trial A) (e : Edge A.n) :
    PaidProfile A.T (32*profileConst A) (bonus P e) := by
  have c := bonus_cont P e
  have r : IntegrableOn (P.G.extra e).B (Ioc 0 A.T) :=
    c.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have eq : EqOn (bonus P e) (fun t => 16 * (P.G.extra e).B t) (Ioc 0 A.T) :=
    fun _ ht => indicator_of_mem ht _
  refine ⟨bonus_meas P e,fun t ht => (eq ht).ge.trans' (mul_nonneg (by norm_num) (bonus_nn ..)),
    (r.const_mul 16).congr ((ae_restrict_mem measurableSet_Ioc).mono (fun _ q => eq.symm q)),?_⟩
  have hm : 0 ≤ profileConst A := zero_le_one.trans (Binary.constant_one ..)
  have b : (∫ t in Icc 0 A.T, (P.G.extra e).B t) ≤ 2*profileConst A :=
    (P.G.path e).physical_integral P.q.c P.q.D _ (P.P.matching_card P.init e)
      (P.P.profile P.init e) hm
  rw [setIntegral_congr_fun measurableSet_Ioc eq,integral_const_mul,←integral_Icc_eq_integral_Ioc]
  linarith only [b]

lemma no_bonus (hn : P.P.adjacentBinary e = ∅) : bonus P e = fun _ => 0 := by
  ext1 t
  simp [bonus,bonus_formula,hn]

lemma bonus_le (a : Ready P ch Mp C₀ p l u t₀) (b : Records P bg p w)
    (s : Records Q bg p w) (he : Timing.key e ∈ H.edgeSet)
    (ht : t ∈ Ioc 0 A.T) : (P.G.extra e).B t ≤ bonus Q e t := by
  have sub : P.P.adjacentBinary e ⊆ Q.P.adjacentBinary e := by
    intro f hf
    exact Q.P.adjacent_iff.mpr ⟨(P.P.adjacent_iff.mp hf).1,(visible_incident a b s he hf).1⟩
  rw [bonus,indicator_of_mem ht,bonus_formula,bonus_formula,Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => mul_nonneg (by norm_num) (sq_nonneg _)))
  apply Finset.sum_le_sum
  intro f hf
  obtain ⟨hv,k⟩ := visible_incident a b s he hf
  have h₁ := P.P.valid P.init (P.P.adjacent_iff.mp hf).2
  have h₂ := Q.P.valid Q.init hv
  have hm := A.omega_compare h₁ h₂ k (Ioc_subset_Icc_self ht)
  have hn : 1 ≤ A.Ω (P.seed f) t := by
    have g := (P.P.profile P.init e ⟨f,hf⟩).lower t (Ioc_subset_Icc_self ht)
    rw [P.P.profile_eq] at g
    exact g
  exact (pow_le_pow_left₀ (zero_le_one.trans hn) hm 2).trans_eq
    (by rw [mul_pow];norm_num)

end
end NewtonI.Tree


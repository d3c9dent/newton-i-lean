import NewtonI.Sync.Boost

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

open PrefixMass
variable {S : Set ℝ}

lemma shell_same (e : Edge A.n) (j : ℕ) (t : ℝ)
    (D : Weights.Density (R.liveTime t) (R.G.path e).d) :
    D.μ.real (((R.earlier t).G.path e).shell j) = D.μ.real ((R.G.path e).shell j) := by
  have h : ∀ᵐ x ∂D.μ, x ∈ Iic (R.liveTime t) := by
    rw [ae_iff]
    exact D.end_time (R.liveTime_mem t).1
  apply measureReal_congr
  filter_upwards [h] with x hx
  have hu := _root_.max_le (show x ≤ R.liveTime t from hx) (R.liveTime_mem t).1
  have he : ((R.earlier t).G.path e).clip x = (R.G.path e).clip x := by
    change min (R.liveTime t) (max x 0) = min R.P.s (max x 0)
    rw [min_eq_right hu,min_eq_right (hu.trans (R.liveTime_mem _).2)]
  simp only [Pulse.shell,mem_ofPred_eq,he]
  rfl

lemma c_shell_w (e : Edge A.n) (j : ℕ) : Continuous (fun t => (R.earlier t).G.wQ e j) := by
  convert R.c_omega e ((R.G.path e).meas_shell j) using 1
  exact funext fun t => R.shell_same e j t ((R.earlier t).G.extra e).ω
lemma c_shell_d (e : Edge A.n) (j : ℕ) : Continuous (fun t => (R.earlier t).G.DQ e j) := by
  convert R.c_dStar e ((R.G.path e).meas_shell j) using 1
  exact funext fun t => R.shell_same e j t ((R.earlier t).G.path e).dStar

lemma D_as_measure (e : Edge A.n) (hm : MeasurableSet S) :
    R.G.D e S = (R.G.path e).dStar.μ.real (S ∩ Ioi 0) := by
  let P := R.G.path e
  rw [P.dStar.apply (hm.inter measurableSet_Ioi) P.dd,
    show S ∩ Ioi 0 ∩ Icc (-P.d) 0 = ∅ by ext; simp;grind,
    measureReal_empty,mul_zero,zero_add,inter_assoc,
    show Ioi 0 ∩ Ioc 0 P.s = Ioc 0 P.s from inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
  exact setIntegral_congr_set (EventuallyEqSet.inter .rfl Ioc_ae_eq_Icc.symm)

lemma c_totalD (e : Edge A.n) (hm : MeasurableSet S) :
    Continuous (fun t => (R.earlier t).G.totalD e S) := by
  change Continuous (fun t => ∑ f ∈ e.neighbors, (R.earlier t).G.D f S)
  apply continuous_finsetSum
  intro f _
  simp_rw [fun t => (R.earlier t).D_as_measure f hm]
  exact R.c_dStar f (hm.inter measurableSet_Ioi)

lemma c_tail (e : Edge A.n) :
    Continuous (fun p : ℝ × ℝ => ((R.earlier p.1).G.μ e).real (tailSet R.G.Δ p.2)) := by
  let P := R.G.path e
  let E := R.G.extra e
  have hd : 0 ≤ R.G.Δ := Real.rpow_nonneg R.nn.le _
  have ht : Continuous (fun p : ℝ × ℝ => (R.liveTime p.1,p.2)) :=
    (R.c_live.comp continuous_fst).prodMk continuous_snd
  have h (p : ℝ × ℝ) := R.reweight e p.1 (show MeasurableSet (tailSet R.G.Δ p.2) from
    Weights.Geometry.outside_meas _ _)
  let := E.ω.finite
  let := E.ω.nonatomic
  let := P.raw.finite
  let := P.raw.nonatomic
  rw [funext h]
  exact ((tails E.ω.μ hd).comp ht).add (((R.c_correction e).comp continuous_fst).mul
    ((tails P.raw.μ hd).comp ht))

lemma c_spread (e : Edge A.n) : Continuous (fun t => (R.earlier t).G.R e) := by
  have h (t : ℝ) : (R.earlier t).G.R e =
      sInf ((fun z => ((R.earlier t).G.μ e).real (tailSet R.G.Δ z)) '' Icc (-R.P.a.a) A.T) := by
    unfold Local.Edges.R PrefixMass.spread
    simp_rw [at_end (((R.earlier t).G.extra e).ω.end_time (R.liveTime_mem t).1)]
    rfl
  rw [funext h]
  exact isCompact_Icc.continuous_sInf (R.c_tail e)

end
end NewtonI.Physical.Trial

import NewtonI.Anchor.Fees
import NewtonI.Physical.Members
import NewtonI.Restore.Gronwall

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
variable {Z₀ : ℝ → Pair}
open Physical Physical.Trial
variable {A : Cover.Family} {P : Trial A} {i j k : Fin A.n} {e : Edge A.n}

lemma run_approx (p : 0 < N) (r : 0 < ρ) (x : Pair) (fit : S ≤ B.T) (hs : s ∈ Icc 0 S)
    (safe : ∀ t ∈ Icc 0 S, ρ ≤ ‖sep (run B N ρ s x t)‖) :
    Approx B N S 0 (run B N ρ s x) := by
  let Z := run B N ρ s x
  have sub : Icc 0 S ⊆ Icc 0 B.T := Icc_subset_Icc_right fit
  have d (t) (h : t ∈ Icc 0 S) : Differential B (pairForce N) Z t := exact_run p r (sub h) (safe _ h)
  have c := run_c p r fit s x
  have nz (t) (h : t ∈ Icc 0 S) : 0 < ‖sep (Z t)‖ := r.trans_le (safe _ h)
  refine ⟨c,fit,nz,?_,?_⟩
  · intro u hu v hv
    have p := uIcc_subset_Icc hu hv
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun t => pos (Z t))
      (fun t h => (d t (p h)).x₁.prodMk (d t (p h)).x₂)
      ((speed_cont c).mono p).intervalIntegrable).symm
  intro u hu v hv
  have p := uIcc_subset_Icc hu hv
  have a (t) (m : t ∈ uIcc u v) :
      HasDerivAt (fun t => speed (Z t)) (drift B N t (Z t)) t := by
    have l := d t (p m)
    simpa only [speed,drift,pos,external,Prod.mk_add_mk,sub_eq_add_neg] using l.v₁.prodMk l.v₂
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt a
    ((drift_cont c fit nz N).mono p).intervalIntegrable
  change ‖speed (Z v) - speed (Z u) - ∫ w in u..v, drift B N w (Z w)‖ ≤ 0
  rw [k,sub_self,norm_zero]

lemma pair_integral {g : ℝ → PhasePoint} (h : IntervalIntegrable g volume s t) :
    (∫ u in s..t, g u) = ((∫ u in s..t, (g u).1), ∫ u in s..t, (g u).2) := by
  apply Prod.ext
  · exact ((ContinuousLinearMap.fst ℝ R3 R3).intervalIntegral_comp_comm h).symm
  exact ((ContinuousLinearMap.snd ℝ R3 R3).intervalIntegral_comp_comm h).symm

def recorded (P : Trial A) (e : Edge A.n) (t : ℝ) : Pair := (P.P.z t e.l, P.P.z t e.r)

lemma particle_cont (P : Trial A) (e : Edge A.n) :
    ContinuousOn (recorded P e) P.P.J :=
  ((P.P.cX _).prodMk (P.P.cV _)).prodMk ((P.P.cX _).prodMk (P.P.cV _))

lemma vel (P : Trial A) (i j : Fin A.n) (hs : s ∈ P.P.J) (ht : t ∈ P.P.J) :
    P.P.V i t - P.P.V i s - (∫ u in s..t,
      A.D.B.E u (P.P.X i u) + pairForce P.N (P.P.y i j u)) =
      P.P.prim i j t-P.P.prim i j s := by
  have c : ContinuousOn (fun u => P.P.force i j u + P.P.E i u) P.P.J := (P.P.cforce i j).add (P.P.cE i)
  have eq (u : ℝ) : A.D.B.E u (P.P.X i u) + pairForce P.N (P.P.y i j u) =
      P.P.force i j u + P.P.E i u := by
    rw [add_comm,pairForce,Physical.Prefix.force,Particles.pairForce,gravity,neg_smul,smul_neg];rfl
  simp_rw [eq]
  unfold Prefix.prim Prefix.U
  rw [←intervalIntegral.integral_add_adjacent_intervals
    ((c.mono (uIcc_subset_Icc P.P.zero hs)).intervalIntegrable)
    ((c.mono (uIcc_subset_Icc hs ht)).intervalIntegrable)]
  abel

theorem truth (h : P.P.Controlled e.l e.r E) :
    Approx A.D.B P.N P.P.s (2*E) (recorded P e) := by
  have c := particle_cont P e
  have nz : ∀ t ∈ P.P.J, 0 < ‖sep (recorded P e t)‖ := fun _ m => P.P.rr e.ne m
  refine ⟨c,P.P.duration,nz,?_,?_⟩
  · intro u hu v hv
    refine (Linear.segment_ftc (x:=fun w => pos (recorded P e w)) ?_
      ((speed_cont c).mono (uIcc_subset_Icc hu hv))).symm
    intro w hw
    have m := uIcc_subset_Icc hu hv hw
    exact ((P.P.regular.dx m e.l).prodMk (P.P.regular.dx m e.r)).hasDerivWithinAt
  intro u hu v hv
  rw [pair_integral
    (((drift_cont c P.P.duration nz P.N).mono (uIcc_subset_Icc hu hv)).intervalIntegrable)]
  have a := vel P e.l e.r hu hv
  have b := vel P e.r e.l hu hv
  have m (w : ℝ) : pairForce P.N (P.P.y e.r e.l w) = -pairForce P.N (P.P.y e.l e.r w) := by
    change pairForce P.N (P.P.X e.r w-P.P.X e.l w) = -pairForce P.N (P.P.X e.l w-P.P.X e.r w)
    rw [←neg_sub,pairForce,pairForce,gravity_neg,smul_neg]
  simp_rw [m] at b
  rw [two_mul]
  exact max_le (le_trans (congrArg norm a).le ((norm_sub_le ..).trans (add_le_add (h v hv).1 (h u hu).1)))
    (le_trans (congrArg norm b).le ((norm_sub_le ..).trans (add_le_add (h v hv).2 (h u hu).2)))

end
end NewtonI.Anchor


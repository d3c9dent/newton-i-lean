import NewtonI.Anchor.Travel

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
variable {N M R T S s t u v a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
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
open NewtonI.Timing NewtonI.Coordinates NewtonI.Seed
open scoped Sym2
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {J : Full A.n} {n : ℕ}
variable {fixed slowMode : Bool}
open Predict (depth slack)
namespace Only
variable (h : Only P J e) (m : Halt P bg J) (a : Stable bg P) (w : Mild P e fixed)
include h m a w

lemma dev (l : i ∈ J.verts) (ht : t ∈ P.P.J) :
    ‖Restore.dev P i t‖ ≤ 1 + 28802*gear A.b fixed := by
  by_cases g : e.touch i
  · have o := (h.controlled m a) t ht
    have p := h.impact a w
    have z : primary P.N / 2 ≤ 1 := by linarith only [primary_one P]
    rcases g with rfl|rfl
    · have j := o.1
      rw [Restore.prim P _ _ ht] at j
      exact (norm_le_norm_sub_add _ (P.P.push e.l e.r t)).trans (add_le_add (j.trans z)
        ((P.P.push_bound e.ne ht).trans p))
    rw [← P.P.I_symm] at p
    have b := o.2
    rw [Restore.prim P _ _ ht] at b
    exact (norm_le_norm_sub_add _ (P.P.push e.r e.l t)).trans (add_le_add (b.trans z)
      ((P.P.push_bound e.ne.symm ht).trans p))
  exact (h.walk m a l g ht).trans (by linarith only [gear_one A fixed,a.primary_room,primary_one P])

lemma speed (l : i ∈ J.verts) (ht : t ∈ P.P.J) :
    ‖P.P.V i t‖ ≤ A.M + A.D.B.Emax + (1 + 28802*gear A.b fixed) := by
  have e : P.P.V i t = (P.P.x i).2 + (∫ u in (0:ℝ)..t, P.P.E i u) + Restore.dev P i t := by
    unfold Restore.dev; abel
  rw [e]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_snd_le _).trans (P.init.compact i))
      (P.field_integral i ht))) (h.dev m a w l ht))

lemma bounded (l : i ∈ J.verts) (ht : t ∈ P.P.J) :
    ‖P.P.z t i‖ + 1 ≤ shell A.M A.D.B.Emax A.b fixed := by
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=P.P.X i) (f':=P.P.V i)
    (fun u hu => P.P.regular.dx (uIcc_subset_Icc P.P.zero ht hu) i)
    (((P.P.cV i).mono (uIcc_subset_Icc P.P.zero ht)).intervalIntegrable)
  let L := A.M + A.D.B.Emax + (1 + 28802*gear A.b fixed)
  have g : 0 ≤ L := (norm_nonneg _).trans (h.speed m a w l ht)
  have b : ‖P.P.X i t-P.P.X i 0‖ ≤ L := by
    rw [← d]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => h.speed m a w l (uIcc_subset_Icc P.P.zero ht (uIoc_subset_uIcc hu)))).trans
        (mul_le_of_le_one_right g (duration A.D.zero (P.P.full ht)))
  have p : ‖P.P.X i 0‖ ≤ A.M := by
    rw [Prefix.X,P.P.regular.initial]
    exact (norm_fst_le _).trans (P.init.compact _)
  change max ‖P.P.X i t‖ ‖P.P.V i t‖ + 1 ≤ _
  rw [←le_sub_iff_add_le,shell]
  unfold L at b
  exact max_le (by linarith only [p,b,norm_le_norm_sub_add (P.P.X i t) (P.P.X i 0)])
    (by linarith only [A.mass,h.speed m a w l ht])

lemma initial (hs : s ∈ P.P.J) (b : ‖x-recorded P e s‖ ≤ primary P.N) :
    Init P.N (radius P.N (depth P) fixed) (shell A.M A.D.B.Emax A.b fixed) x := by
  have i := gear_one A fixed
  have g := shell_ge A fixed
  have v : J.Adj e.l e.r := SimpleGraph.Subgraph.mem_edgeSet.mp h.inside
  refine ⟨P.nn,a.positive _,i.trans g,?_,?_⟩
  · apply (norm_le_norm_sub_add _ (recorded P e s)).trans
    rw [add_comm]
    apply le_trans (add_le_add le_rfl (b.trans (primary_one P)))
    rw [←le_sub_iff_add_le]
    exact max_le (le_sub_iff_add_le.mpr (h.bounded m a w (J.edge_vert v) hs))
      (le_sub_iff_add_le.mpr (h.bounded m a w (J.edge_vert v.symm) hs))
  have z := P.nn
  have p := a.funds.dp
  refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans i) g 2)
  unfold radius gear
  split
  · rw [one_pow];exact le_of_eq (by field_simp)
  have d : depth P ≤ A.b := (Real.rpow_le_rpow_of_exponent_le P.one P.q.shallow).trans P.scale.ge
  exact le_trans (le_of_eq (show P.N⁻¹*(1/(P.N⁻¹/depth P^2))=depth P^2 by field_simp))
    (pow_le_pow_left₀ p.le d _)
end Only

end
end NewtonI.Anchor

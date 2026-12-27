import NewtonI.Stop.Attain
import NewtonI.Stop.Initial
import NewtonI.Descent.Paper
import NewtonI.Early.Paper

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open Pair Weights Passage
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
open Descent
def Mid (P : Trial A) :=
  ∃ e, P.passing e ∧ P.N^(-(7:ℝ)/25) < P.G.Q e ∧ P.G.Q e < P.N^(-P.q.c) ∧
    P.G.θ e = P.N^P.q.df

def FastMass (A : Cover.Family) (bg : Physical.Background) (h : 0 < err) :=
  {x | ∃ R : Trial A, ∃ e : Edge A.n, R.q = qChoice bg err h ∧
        R.P.x = x ∧ R.Stopped ∧
        R.passing e ∧ R.G.Q e ≤ R.N^(-(7:ℝ)/25) ∧ R.G.θ e = R.N^(df bg err)}

lemma high_excluded (u : Usable P ch C₀ C) (hc : 2 ≤ C₀)
    (cap : C₀ < P.N^(df bg err-dg bg err)) (he : P.N^(-P.q.c) ≤ P.G.Q e) :
    P.G.θ e < P.N^P.q.df := by
  have pl : P.penalty C₀ e ≤ dg bg err * Real.log P.N :=
    (Finset.single_le_sum (f:=P.penalty C₀) (fun i _ => P.penalty_nn _ i) (Finset.mem_univ e)).trans u.aggregate
  have r := P.angle_price hc he
  refine lt_of_le_of_lt (r.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr pl) (by linarith))) ?_
  rw [mul_comm (dg bg err),← Real.rpow_def_of_pos P.nn, u.choice]
  change C₀ * P.N ^ dg bg err < P.N ^ df bg err
  rwa [Real.rpow_sub P.nn, lt_div_iff₀ (Real.rpow_pos_of_pos P.nn _)] at cap

lemma depth_hit (u : Usable P ch C₀ C) (ne : ¬ P.P.tiny e)
    (hit : P.N^P.q.df ≤ (P.G.path e).φ (P.G.w e) * P.G.θ e) :
    P.passing e ∧ P.G.θ e = P.N^P.q.df := by
  have lo : P.N^(0.08:ℝ) < P.G.w e := by
    by_contra! v
    have z : (P.G.path e).φ (P.G.w e) = 0 := ramp_low (P.G.path e).φ_order v
    rw [z,zero_mul] at hit
    exact (Real.rpow_pos_of_pos P.nn _).not_ge hit
  have l : 2*P.L.lam ≤ 0.08 := by
    rw [Trial.L,u.choice]
    change 2 * lam bg ≤ 0.08
    have a := lam_small bg
    norm_num at a
    linarith
  have pass : P.passing e := ⟨(P.proposition_local u.stop).large e
    ((Real.rpow_le_rpow_of_exponent_le P.one l).trans lo.le),ne⟩
  exact ⟨pass,le_antisymm (P.penetration u.stop pass)
    (hit.trans (mul_le_of_le_one_left (P.G.θ_pos e).le (ramp_one _ _ _)))⟩

lemma alternatives (u : Usable P ch C₀ C) (hc : 2 ≤ C₀)
    (cap : C₀ < P.N^(df bg err-dg bg err)) (w : P.weightSize) (failed : ¬ Safe P ch C₀) :
    ¬ NoGraph P ch ∨ Mid P ∨ P.P.x ∈ Descent.atLimit A ch C₀ ∨ P.P.x ∈ FastMass A bg h₀ := by
  by_cases g : NoGraph P ch
  swap; · exact .inl g
  by_cases b : TotalClear P C₀ (dg bg err)
  swap; · exact .inr (.inr (.inl ⟨P,⟨u.toPrefixOK,le_of_not_gt b⟩,rfl⟩))
  have d : ¬ DepthClear P := fun j => failed ⟨g,u.bulk.strict,
    ⟨P.strict u.stop w,fun _ he => P.incident_strict u.stop he⟩,j,b⟩
  unfold DepthClear at d
  push Not at d
  obtain ⟨e,ne,h⟩ := d
  obtain ⟨p,j⟩ := depth_hit u ne h
  right
  rcases lt_or_ge (P.G.Q e) (P.N^(-P.q.c)) with l|r
  · rcases lt_or_ge (P.N^(-(7:ℝ)/25)) (P.G.Q e) with f|s
    · exact .inl ⟨e,p,f,l,j⟩
    · rw [u.choice] at j
      exact .inr (.inr ⟨P,e,u.choice,rfl,u.stop,p,s,j⟩)
  exact False.elim ((high_excluded u hc cap r).ne j)

end
end NewtonI.Stop

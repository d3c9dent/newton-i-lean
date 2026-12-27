import NewtonI.Stop.Motion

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

lemma c_mask (P : Trial A) (i j : Fin A.n) :
    Continuous (fun t => (P.earlier t).maskAt i j) := by
  have b : Continuous (fun t => (P.earlier t).w i j) := by
    by_cases h : i ≠ j
    · simp only [Trial.w,Mask.value _ h]
      exact P.c_weight _
    simp only [Trial.w,Mask.weight,dif_neg h]
    exact continuous_const
  exact (ramp_cont (P.F/2) P.F).comp b

lemma c_smooth (P : Trial A) (i : Fin A.n) :
    Continuous (fun x : ℝ × ℝ =>
      (P.earlier x.1).P.smooth i ((P.earlier x.1).maskAt i) ((P.earlier x.1).liveTime x.2)) := by
  let time := fun x : ℝ × ℝ => (P.earlier x.1).liveTime x.2
  have f (j : Fin A.n) : Continuous (fun x => P.P.push i j (time x)) :=
    c_integ (P.P.cforce i j) (joint P) (fun x => clip_at P _ _)
  have g : Continuous (fun x => ∫ u in (0:ℝ)..time x, P.P.E i u) :=
    c_integ (P.P.cE i) (joint P) (fun x => clip_at P _ _)
  have w (x : ℝ × ℝ) :=
    (P.earlier x.1).P.smooth_eq i ((P.earlier x.1).maskAt i) ((P.earlier x.1).liveTime_mem x.2)
  rw [funext w]
  exact ((continuous_finsetSum _ fun j _ => f j).sub
    (continuous_finsetSum _ fun j _ => ((c_mask P i j).comp continuous_fst).smul (f j))).sub g

def fieldMargin (P : Trial A) (i : Fin A.n) (s : ℝ) :=
  ‖P.P.smooth i (P.maskAt i) (P.liveTime s)‖ - allowance A.n P.q.γ P.q.C₁ (P.liveTime s)

lemma c_field (P : Trial A) (i : Fin A.n) :
    Continuous (fun x : ℝ × ℝ => fieldMargin (P.earlier x.1) i x.2) := by
  have a : Continuous (allowance A.n P.q.γ P.q.C₁) := by
    unfold allowance varrho
    fun_prop
  exact (c_smooth P i).norm.sub (a.comp (joint P))

lemma smooth_iff (P : Trial A) : Smooth P ↔ ∀ i, ∀ t ∈ A.I, fieldMargin P i t < 0 := by
  constructor
  · intro h i t _
    exact sub_neg.mpr (h i _ (P.liveTime_mem t))
  intro h i t ht
  have q := h i t (P.P.full ht)
  rwa [fieldMargin,P.live_eq ht,sub_neg] at q

end
end NewtonI.Stop

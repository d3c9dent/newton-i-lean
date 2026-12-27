import NewtonI.Extreme.Geometric

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Extreme
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)
open SimpleGraph
open Physical.Prefix
open NewtonI.Descent (Band bands depth speed Class price tile wheels tick)
open NewtonI.Run (Draw)
variable {r z Qm ρ ξ : ℝ} {e : Physical.Edge A.n}
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open NewtonI.Descent (visit_outer visited union_price deep_cost banded)
variable {F : NewtonBackground} {v : Band}

def ticket (ch : FixedChoice bg err h₀) (C₀ : ℝ) (e : Physical.Edge A.n)
    (v : Band) (j : ℕ) : Set (State A.n) :=
  realized (A:=A) (visited ch C₀ {e} (fun _ => speed v) (fun _ => depth C₀ v)
    (fun _ => tick bg A.n C₀ v j))

def cell (ch : FixedChoice bg err h₀) (C₀ z : ℝ) (e : Physical.Edge A.n)
    (v : Band) : Set (State A.n) :=
  {x | z ≤ depth C₀ v * (speed v)^2 ∧
    ∃ j ∈ Finset.range ⌊wheels bg A.n C₀ v⌋₊, x ∈ ticket (A:=A) ch C₀ e v j}

def fee (F : NewtonBackground) (bg : Physical.Background) :=
  F.Cf^2 * 2 * price bg

lemma fee_pos (F : NewtonBackground) (bg : Physical.Background) : 0 < fee F bg :=
  mul_pos (mul_pos (pow_pos F.hCf _) (by norm_num)) (Descent.price_pos bg)

lemma single_clock (F : NewtonBackground) (s : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (l : 1 ≤ Real.log A.n)
    (w : SparseWindow bg 1 (pinParam bg 0).chi A.n)
    (e : Physical.Edge A.n) (v : Band) (j : ℕ) :
    product F.seedLaw A.n (ticket (A:=A) ch C₀ e v j) ≤
      Descent.cap F ^ 2 * (2 * volume (tile bg (A.n:ℝ)⁻¹ (speed v) (depth C₀ v))) := by
  have b : (({e} : Finset _).card:ℝ) ≤ 1 * Real.log A.n := by simpa using l
  have u := visit_outer (Q:=fun _ => speed v) (D:=fun _ => depth C₀ v)
    (T:=fun _ => tick bg A.n C₀ v j) F s m (by norm_num) w b
  simpa only [ticket,Finset.card_singleton,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
    pow_one] using u

lemma cell_mass (F : NewtonBackground) (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (l : 1 ≤ Real.log A.n) (hn : 0 < (A.n:ℝ))
    (w : SparseWindow bg 1 (pinParam bg 0).chi A.n)
    (e : Physical.Edge A.n) (v : Band) :
    product F.seedLaw A.n (cell (A:=A) ch C₀ z e v) ≤
      ENNReal.ofReal (fee F bg * (A.n:ℝ)⁻¹^2 * tailWeight C₀ z v) := by
  by_cases h : z ≤ depth C₀ v * (speed v)^2
  · have r := deep_cost bg (inv_pos.mpr hn) (Descent.speed_pos v)
      (Descent.depth_large s.cutoff v) rfl
    let p := fun _ : ℕ => Descent.cap F ^ 2 *
      (2 * volume (tile bg (A.n:ℝ)⁻¹ (speed v) (depth C₀ v)))
    refine (union_price _ (U:=cell (A:=A) ch C₀ z e v) (s:=Finset.range ⌊wheels bg A.n C₀ v⌋₊)
      (ticket (A:=A) ch C₀ e v) p (fun _ u => u.2)
      (fun j _ => single_clock F s m l w e v j)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,tailWeight,ite_eq_left h]
    refine le_trans ?_ ((mul_le_mul_right r (Descent.cap F ^ 2 * 2)).trans_eq ?_)
    · unfold tile wheels
      exact le_of_eq (by ac_rfl)
    rw [Descent.cap,← ENNReal.ofReal_pow F.hCf.le,← ENNReal.ofReal_ofNat (n:=2),
      ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by unfold fee;ring)
  have a : cell (A:=A) ch C₀ z e v = ∅ := Set.eq_empty_of_forall_notMem fun _ u => h u.1
  rw [a,measure_empty]
  exact bot_le


end
end NewtonI.Extreme


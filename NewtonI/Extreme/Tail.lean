import NewtonI.Extreme.Visits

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

def impact (P : Trial A) (e : Physical.Edge A.n) := P.G.θ e * (P.G.Q e)^2

def rare (A : Cover.Family) (ch : FixedChoice bg err h₀) (C₀ z : ℝ) :=
  realized fun P : Trial A =>
    PrefixOK P ch C₀ ∧ ∃ e, 0 < P.penalty C₀ e ∧ z < impact P e

def oneEdge (ch : FixedChoice bg err h₀) (C₀ z : ℝ) (e : Physical.Edge A.n) :=
  {x | ∃ v ∈ bands A.n (dg bg err), x ∈ cell (A:=A) ch C₀ z e v}

lemma locate (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n) :
    ∀ x ∈ rare A ch C₀ z, ∃ e ∈ Finset.univ, x ∈ oneEdge (A:=A) ch C₀ z e := by
  rintro x ⟨P,⟨a,e,p,t⟩,eq⟩
  obtain ⟨v,o,_,h,cl,hd,j,hj,vj⟩ := banded a s m p
  have prob : z ≤ depth C₀ v*(speed v)^2 := t.le.trans
    (mul_le_mul cl.2.2.2 (pow_le_pow_left₀ (P.G.QQ e).le cl.2.1 2)
      (sq_nonneg _) (zero_le_one.trans (Descent.depth_large s.cutoff v)))
  refine ⟨e,Finset.mem_univ _,v,o,prob,j,hj,P,⟨a,?_⟩,eq⟩
  rintro ⟨f,hf⟩
  obtain rfl := Finset.mem_singleton.mp hf
  exact ⟨h,cl.1,cl.2.1,cl.2.2.1,cl.2.2.2,hd,vj⟩

lemma one_mass (F : NewtonBackground) (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (l : 1 ≤ Real.log A.n) (hn : 0 < (A.n:ℝ))
    (w : SparseWindow bg 1 (pinParam bg 0).chi A.n)
    (hz : 0 < z) (e : Physical.Edge A.n) :
    product F.seedLaw A.n (oneEdge (A:=A) ch C₀ z e) ≤
      ENNReal.ofReal (fee F bg * (A.n:ℝ)⁻¹^2 * (4/z)) := by
  let Y (v : Band) := ENNReal.ofReal (fee F bg * (A.n:ℝ)⁻¹^2 * tailWeight C₀ z v)
  refine (union_price _ (s:=bands A.n (dg bg err)) (U:=oneEdge (A:=A) ch C₀ z e)
    (cell (A:=A) ch C₀ z e) Y (fun _ u => u)
    (fun v _ => cell_mass F s m l hn w e v)).trans ?_
  unfold Y
  have p := fee_pos F bg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => mul_nonneg (by positivity)
    (tail_nn s.cutoff z v)),← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (total_weight s.cutoff hz _ _) (by positivity))

/-- The price has no dependence on the particle number or the threshold. -/
theorem rare_mass (F : NewtonBackground) (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (l : 1 ≤ Real.log A.n) (hn : 0 < (A.n:ℝ))
    (w : SparseWindow bg 1 (pinParam bg 0).chi A.n)
    (hz : 0 < z) :
    product F.seedLaw A.n (rare A ch C₀ z) ≤ ENNReal.ofReal (4 * fee F bg / z) := by
  refine (union_price _ (oneEdge (A:=A) ch C₀ z)
    (fun _ => ENNReal.ofReal (fee F bg * (A.n:ℝ)⁻¹^2 * (4/z)))
    (locate s m) (fun e _ => one_mass F s m l hn w hz e)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have c : (Fintype.card (Physical.Edge A.n):ℝ) ≤ (A.n:ℝ)^2 := by
    exact_mod_cast Descent.edge_card A.n
  have p := fee_pos F bg
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
  field_simp


end
end NewtonI.Extreme

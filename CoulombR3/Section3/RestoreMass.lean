import CoulombR3.Section3.RestoreField
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

variable {j₀ : Sym2 (Fin n)}
def scale (v N : ℝ) := N^(-(1/3:ℝ)+v)
def amp (v N : ℝ) := N^(3*v)

structure Slow (T : Twin P Q) (e : Sym2 (Fin n)) (v : ℝ) : Prop where
  ne : ¬e.IsDiag
  l : (labels T.size T.l.one e).initialScale ≤ scale v n
  r : (labels T.size T.r.one e).initialScale ≤ scale v n

structure Control (T : Twin P Q) (e : Sym2 (Fin n)) (v C : ℝ) : Prop where
  radius : ∀ u ∈ common P Q, Repeat.radius (labels T.size T.l.one e) u ≤ C * scale v n
  mass : (∫ u in common P Q, T.K e u) ≤ C * amp v n
  moment : ∃ z ∈ common P Q, (∫ u in common P Q, |u-z| * T.K e u) ≤ C

lemma moment_real (T : Twin P Q) (e : Sym2 (Fin n))
    (h : Repeat.cost 2 n (duration P Q) (radius (labels T.size T.l.one e))
      (radius (labels T.size T.r.one e)) ≤ C) :
    ∃ z ∈ common P Q, (∫ u in common P Q, |u-z| * T.K e u) ≤ C := by
  have p := regular (labels T.size T.l.one e) T.l.zero (min_le_left P.t₁ Q.t₁)
  have q := regular (labels T.size T.r.one e) T.r.zero (min_le_right P.t₁ Q.t₁)
  obtain ⟨z,mem,eq⟩ := (minimum_cost T.l.positive (by norm_num : (0:ℝ) ≤ 2) T.ha p q).2
  refine ⟨z,mem,?_⟩
  have ci : ContinuousOn (fun u => |u-z| * T.K e u) (common P Q) :=
    ((continuous_id.sub continuous_const).abs.continuousOn).mul (K_cont T e)
  have nn (u) (hu : u ∈ common P Q) := mul_nonneg (abs_nonneg (u-z)) (K_nonneg T e hu)
  have lhs := ofReal_integral_eq_lintegral_ofReal (ci.integrableOn_compact (μ:=volume) isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc nn)
  have cq : 0 ≤ Repeat.cost 2 n (duration P Q) (radius (labels T.size T.l.one e))
      (radius (labels T.size T.r.one e)) := by
    apply le_ciInf
    intro x
    exact setIntegral_nonneg measurableSet_Icc fun u hu => mul_nonneg (abs_nonneg _) (K_nonneg T e hu)
  apply (ENNReal.ofReal_le_ofReal_iff (cq.trans h)).mp
  rw [lhs]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  rw [← eq]
  apply le_of_eq
  apply setLIntegral_congr_fun measurableSet_Icc
  intro u hu
  simp only [wordKernel,indicator_of_mem hu,ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

lemma mass_real (T : Twin P Q) (e : Sym2 (Fin n)) (c : 0 ≤ C)
    (h : (∫⁻ u in common P Q, wordKernel 2 n (duration P Q) (radius (labels T.size T.l.one e))
      (radius (labels T.size T.r.one e)) u) ≤ ENNReal.ofReal C) :
    (∫ u in common P Q, T.K e u) ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff c).mp
  rw [ofReal_integral_eq_lintegral_ofReal ((K_cont T e).integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ ht => K_nonneg T e ht)]
  refine le_trans (le_of_eq ?_) h
  apply setLIntegral_congr_fun measurableSet_Icc
  intro u hu
  unfold wordKernel
  rw [indicator_of_mem hu]
  rfl

end
end CoulombR3.Section3.Restoration

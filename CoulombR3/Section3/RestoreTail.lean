import CoulombR3.Section3.RestoreInside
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

variable {i₀ j₀ l : Fin n} {s t₀ u : ℝ}

variable {p : LocalTestParams}
def sizeKick (P Q : GroupSystem n) (i j : Fin n) (S : Set ℝ) :=
  ∫ u in S, ‖kick P Q i j u‖

lemma bill_part (T : Twin P Q) (ne : i₀ ≠ j₀) {S : Set ℝ} (ms : MeasurableSet S)
    (sub : S ⊆ common P Q) (a : 0 ≤ M)
    (pos : ∀ u ∈ S, ‖dy P Q i₀ j₀ u‖ ≤ M*|u-s|)
    (m : (∫ u in S, |u-s| * T.K s(i₀,j₀) u) ≤ C) :
    sizeKick P Q i₀ j₀ S ≤ M*C := by
  have i := ((kick_cont T i₀ j₀).norm.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set sub
  have q : IntegrableOn (fun u => |u-s| * T.K s(i₀,j₀) u) S :=
    ((((continuousOn_id.sub continuousOn_const).abs).mul
      (K_cont T _)).integrableOn_compact isCompact_Icc).mono_set sub
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m a)
  rw [← integral_const_mul]
  apply setIntegral_mono_on i (q.const_mul M) ms
  intro u hu
  apply (kick_le T ne (sub hu)).trans
  rw [← mul_assoc M,mul_comm _ (T.K _ _)]
  exact mul_le_mul_of_nonneg_left (pos u hu) (K_nonneg T _ (sub hu))

lemma bill_match (T : Twin P Q) (fit : duration P Q ≤ B.T)
    (c : 0 ≤ C) (m : 0 ≤ M) (a : 0 ≤ Y)
    (y : Stays P Q i₀ Y) (z : Stays P Q j₀ Y) (ne : i₀ ≠ j₀)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (zero : dy P Q i₀ j₀ s = 0) (start : dw P Q i₀ j₀ s = 0)
    (whole : (∫ u in common P Q, |u-s| * T.K s(i₀,j₀) u) ≤ C)
    (tail : (∫ u in common P Q \ window p n (duration P Q) s, |u-s| * T.K s(i₀,j₀) u) ≤ hν p n) :
    sizeKick P Q i₀ j₀ (common P Q) ≤ matchFee B p C M Y n := by
  have mw := window_meas p n (duration P Q) s
  have i : IntegrableOn (fun u => ‖kick P Q i₀ j₀ u‖) (common P Q) :=
    (kick_cont T i₀ j₀).norm.integrableOn_compact isCompact_Icc
  have ci : ContinuousOn (fun u => |u-s| * T.K s(i₀,j₀) u) (common P Q) :=
    (continuousOn_id.sub continuousOn_const).abs.mul (K_cont T _)
  unfold sizeKick
  rw [← integral_inter_add_sdiff mw i]
  exact add_le_add (bill_part T ne (measurableSet_Icc.inter mw) inter_subset_left
    (paid B p c m a n (by positivity)).1
    (fun u hu => matching_point T fit c m a y z ne h h' hs zero start whole hu.2)
    ((restrict inter_subset_left ci (fun u hu => mul_nonneg (abs_nonneg _) (K_nonneg T _ hu))).trans whole))
    (bill_part T ne (measurableSet_Icc.diff mw) sdiff_subset (by positivity : 0 ≤ 2*Y)
      (fun u hu => y.pin T z hs zero hu.1) tail)

lemma bill_any (T : Twin P Q) (i j : Fin n) (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖∫ t in s..u, kick P Q i j t‖ ≤ sizeKick P Q i j (common P Q) := by
  have a := (kick_cont T i j).integrableOn_compact (μ:=volume) isCompact_Icc
  exact cost_on (uIcc_subset_Icc hs hu) measurableSet_Icc a a.norm (fun _ _ => le_rfl)

end
end CoulombR3.Section3.Restoration

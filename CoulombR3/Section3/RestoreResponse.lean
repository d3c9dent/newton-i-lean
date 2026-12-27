import CoulombR3.Section3.RestoreDifference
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

def coeffSlow (B : ExtendedBackground) (C : ℝ) :=
  (1+2*multiplier (2*C+B.L0)*(1+2*C+B.L0))*(1+B.L0*C)
lemma coeffSlow_pos (B : ExtendedBackground) (c : 0 ≤ C) : 0 < coeffSlow B C := by
  have := B.hL0
  unfold coeffSlow multiplier
  positivity

lemma response (cur : Curvature B) (fit : duration P Q ≤ B.T) (c : 0 ≤ C)
    (vp : 0 < v) (ne : i₀ ≠ j₀) (h : Control T s(i₀,j₀) v C)
    (hs : s ∈ common P Q) (ht : t₀ ∈ common P Q) (y : 0 ≤ Y) (m : 0 ≤ M)
    (phase : ∀ u ∈ uIcc s t₀, ‖dx P Q j₀ u‖ ≤ Y)
    (drive : ∀ u ∈ uIcc s t₀, ‖excess B P Q i₀ j₀ s u‖ ≤ M) :
    distE P Q i₀ j₀ t₀ ≤ coeffSlow B C * amp v n *
      (distE P Q i₀ j₀ s + M + scale v n * Y) := by
  have al := fit.trans B.hT_le_one
  have sub := uIcc_subset_Icc hs ht
  have hl := B.hL0
  obtain ⟨mass,z,mom⟩ := widened h B.L0 hl al sub
  let D := B.L0*(C*scale v n)*Y
  have dp : 0 ≤ D := by unfold D scale; positivity
  have rest (u) (hu : u ∈ uIcc s t₀) :
      ‖dw P Q i₀ j₀ u - dw P Q i₀ j₀ s - ∫ r in s..u, load B P Q i₀ j₀ r‖ ≤ M+D := by
    rw [identity T fit i₀ j₀ hs (sub hu)]
    apply (norm_add_le ..).trans
    refine add_le_add (drive u hu) (le_trans ?_ (mul_le_of_le_one_right dp (apart al hs (sub hu))))
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have a := uIcc_subset_uIcc left_mem_uIcc hu (uIoc_subset_uIcc hr)
    exact shift_price cur fit ne h (sub a) (phase _ a)
  have fin := arc_response (apart al hs ht) (C:=2*C+B.L0) (by positivity)
    (add_nonneg m dp)
    (w₀:=dw P Q i₀ j₀) (x:=dy P Q i₀ j₀) (f:=load B P Q i₀ j₀)
    (b₁:=fun u => 2*T.K s(i₀,j₀) u+B.L0)
    ((((vc T i₀).sub (vc T j₀)).mono sub).intervalIntegrable)
    (((load_cont T fit i₀ j₀).mono sub).intervalIntegrable)
    ((((continuousOn_const.mul (K_cont T _)).add continuousOn_const).mono sub).intervalIntegrable)
    (fun _ hu => add_nonneg (mul_nonneg (by norm_num) (K_nonneg T _ (sub hu))) hl)
    (fun _ hu _ hv => move_pair T _ _ (sub hu) (sub hv))
    (fun _ hu => price T B ne (sub hu)) rest mass mom

  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := T.size; omega)
  have ha : 1 ≤ amp v n := Real.one_le_rpow hn (by positivity)
  have ph : 0 ≤ distE P Q i₀ j₀ s := by unfold distE; positivity
  have ps : 0 ≤ scale v n * Y := by unfold scale; positivity
  have l : 0 ≤ multiplier (2*C+B.L0) := by unfold multiplier; positivity
  apply fin.trans
  rw [coeffSlow,mul_right_comm _ (1+B.L0*C),mul_assoc _ (1+B.L0*C)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · linarith only [ha,mul_nonneg l (sub_nonneg.mpr ha),mul_nonneg (mul_nonneg l hl) (sub_nonneg.mpr ha)]
  change distE P Q i₀ j₀ s + (M+D) ≤ _
  unfold D
  linarith only [ps,mul_nonneg (mul_nonneg hl c) (add_nonneg ph m)]

end
end CoulombR3.Section3.Restoration

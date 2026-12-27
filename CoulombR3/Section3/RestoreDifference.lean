import CoulombR3.Section3.RestoreMotion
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

def radial (B : ExtendedBackground) (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) :=
  inc B u (Q.x j u) (edgeX P i j u) - inc B u (Q.x j u) (edgeX Q i j u)
def changeBase (B : ExtendedBackground) (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) :=
  inc B u (P.x j u) (edgeX P i j u) - inc B u (Q.x j u) (edgeX P i j u)
def load (B : ExtendedBackground) (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) :=
  (2:ℝ) • kick P Q i j u + radial B P Q i j u

lemma split_field (B : ExtendedBackground) (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) :
    bg B P Q i u - bg B P Q j u = radial B P Q i j u + changeBase B P Q i j u := by
  have e (a b : R3) : a+(b-a) = b := by abel
  simp only [bg,radial,changeBase,inc,edgeX,e]
  abel

lemma price (T : Twin P Q) (B : ExtendedBackground) (ne : i₀ ≠ j₀) (hu : u ∈ common P Q) :
    ‖load B P Q i₀ j₀ u‖ ≤ (2*T.K s(i₀,j₀) u+B.L0)*‖dy P Q i₀ j₀ u‖ := by
  unfold load
  refine le_trans (norm_add_le ..) ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),add_mul,mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (kick_le T ne hu) (by norm_num)) ?_
  rw [edge_eq]
  exact inc_lip B u _ _ _

lemma shift_price (cur : Curvature B) (fit : duration P Q ≤ B.T) (ne : i₀ ≠ j₀)
    (h : Control T s(i₀,j₀) v C) (hu : u ∈ common P Q) (q : ‖dx P Q j₀ u‖ ≤ Y) :
    ‖changeBase B P Q i₀ j₀ u‖ ≤ B.L0 * (C*scale v n)*Y := by
  have m := h.radius u hu
  rw [Twin.norm_edge _ _ _ _ ne] at m
  apply le_trans (cur u ⟨hu.1,hu.2.trans fit⟩ (P.x j₀ u) (Q.x j₀ u) (edgeX P i₀ j₀ u))
  exact mul_le_mul (mul_le_mul_of_nonneg_left m B.hL0) q (norm_nonneg _)
    (mul_nonneg B.hL0 ((norm_nonneg _).trans m))

lemma one_x (p : Physical P) (i : Fin n) : ContinuousOn (P.x i) (Icc 0 P.t₁) := by
  rw [← p.zero]; exact P.hx_cont i

variable (T) (fit : duration P Q ≤ B.T)
include T fit

lemma bg_cont (i : Fin n) : ContinuousOn (bg B P Q i) (common P Q) :=
  (B.hE_cont.comp (continuousOn_id.prodMk ((one_x T.l i).mono PinMoment.left))
    (fun _ h => ⟨⟨h.1,h.2.trans fit⟩,trivial⟩)).sub
  (B.hE_cont.comp (continuousOn_id.prodMk ((one_x T.r i).mono PinMoment.right))
    (fun _ h => ⟨⟨h.1,h.2.trans fit⟩,trivial⟩))

lemma radial_cont (i j : Fin n) : ContinuousOn (radial B P Q i j) (common P Q) := by
  have x : common P Q ⊆ Icc 0 B.T := Icc_subset_Icc_right fit
  have y := (one_x T.r j).mono (PinMoment.right (P:=P))
  exact (inc_cont x y (((one_x T.l i).sub (one_x T.l j)).mono PinMoment.left)).sub
    (inc_cont x y (((one_x T.r i).sub (one_x T.r j)).mono PinMoment.right))

lemma load_cont (i j : Fin n) : ContinuousOn (load B P Q i j) (common P Q) :=
  ((continuousOn_const (c:=(2:ℝ))).smul (kick_cont T i j)).add (radial_cont T fit i j)

lemma identity (i j : Fin n) (hs : s ∈ common P Q) (ht : t₀ ∈ common P Q) :
    dw P Q i j t₀ - dw P Q i j s - (∫ r in s..t₀, load B P Q i j r) =
      excess B P Q i j s t₀ + ∫ r in s..t₀, changeBase B P Q i j r := by
  have sub := uIcc_subset_Icc hs ht
  have ci := ((bg_cont T fit i).mono sub).intervalIntegrable (μ:=volume)
  have cj := ((bg_cont T fit j).mono sub).intervalIntegrable (μ:=volume)
  have ck := ((kick_cont T i j).mono sub).intervalIntegrable (μ:=volume)
  have cr := ((radial_cont T fit i j).mono sub).intervalIntegrable (μ:=volume)
  have eq : changeBase B P Q i j = fun r =>
      (bg B P Q i r - bg B P Q j r) - radial B P Q i j r := by
    funext r; rw [split_field]; abel
  have q : IntervalIntegrable (fun r => (2:ℝ) • kick P Q i j r) volume s t₀ := ck.smul (2:ℝ)
  unfold load excess resid dw
  rw [eq, intervalIntegral.integral_sub (ci.sub cj) cr,intervalIntegral.integral_sub ci cj,
    intervalIntegral.integral_add q cr,intervalIntegral.integral_smul]
  abel

end
end CoulombR3.Section3.Restoration

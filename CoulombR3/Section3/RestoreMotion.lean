import CoulombR3.Section3.RestoreSpan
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

def dx (P Q : GroupSystem n) (i : Fin n) (u : ℝ) := P.x i u - Q.x i u
def dv (P Q : GroupSystem n) (i : Fin n) (u : ℝ) := P.v i u - Q.v i u
def err (P Q : GroupSystem n) (i : Fin n) (u : ℝ) := ‖dx P Q i u‖+‖dv P Q i u‖
def edgeX (P : GroupSystem n) (i j : Fin n) (u : ℝ) := P.x i u - P.x j u
def dy (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) := dx P Q i u - dx P Q j u
def dw (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) := dv P Q i u - dv P Q j u
def distE (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) :=
  ‖dy P Q i j u‖+‖dw P Q i j u‖
def single (P : GroupSystem n) (i j : Fin n) (u : ℝ) :=
  (n:ℝ)⁻¹ • coulombK (edgeX P i j u)
def kick (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) :=
  single P i j u - single Q i j u
def bg (B : ExtendedBackground) (P Q : GroupSystem n) (i : Fin n) (u : ℝ) :=
  B.E u (P.x i u) - B.E u (Q.x i u)
def resid (B : ExtendedBackground) (P Q : GroupSystem n) (i : Fin n) (s t : ℝ) :=
  dv P Q i t - dv P Q i s - ∫ u in s..t, bg B P Q i u
def excess (B : ExtendedBackground) (P Q : GroupSystem n) (i j : Fin n) (s t : ℝ) :=
  resid B P Q i s t - resid B P Q j s t - (2:ℝ) • ∫ u in s..t, kick P Q i j u

lemma edge_eq : dy P Q i₀ j₀ u = edgeX P i₀ j₀ u - edgeX Q i₀ j₀ u := by
  unfold dy dx edgeX; abel
lemma swap : kick P Q j₀ i₀ u = -kick P Q i₀ j₀ u := by
  have h (R : GroupSystem n) : edgeX R j₀ i₀ u = -edgeX R i₀ j₀ u := (neg_sub ..).symm
  simp only [kick,single,coulombK,h,norm_neg,smul_neg]
  abel

lemma one_cont (p : Physical P) (i j : Fin n) :
    ContinuousOn (single P i j) (Icc 0 P.t₁) := by
  by_cases h : i = j
  · subst j
    have z : single P i i = fun _ => 0 := by funext u; simp [single,edgeX,coulombK]
    rw [z]; exact continuousOn_const
  rw [← p.zero]
  exact (continuousOn_const (c:=(n:ℝ)⁻¹)).smul (P.coulombK_continuousOn ⟨by rw [p.one],h⟩)

lemma kick_le (T : Twin P Q) (ne : i₀ ≠ j₀) (hu : u ∈ common P Q) :
    ‖kick P Q i₀ j₀ u‖ ≤ T.K s(i₀,j₀) u * ‖dy P Q i₀ j₀ u‖ := by
  rw [kick,single,single,← smul_sub,Twin.K,sec,Twin.norm_edge _ _ _ _ ne,
    Twin.norm_edge _ _ _ _ ne,edge_eq]
  exact norm_coulombK_sub_le T.l.positive
    (norm_pos_iff.mp (T.l.history_ok (PinMoment.left hu) i₀ j₀ ne))
    (norm_pos_iff.mp (T.r.history_ok (PinMoment.right hu) i₀ j₀ ne))

variable (T)
include T
lemma kick_cont (i j : Fin n) : ContinuousOn (kick P Q i j) (common P Q) :=
  ((one_cont T.l i j).mono PinMoment.left).sub ((one_cont T.r i j).mono PinMoment.right)
lemma vc (i : Fin n) : ContinuousOn (dv P Q i) (common P Q) :=
  ((P.hv_cont i).mono (by rw [T.l.zero]; exact PinMoment.left)).sub
    ((Q.hv_cont i).mono (by rw [T.r.zero]; exact PinMoment.right))
lemma xc (i : Fin n) : ContinuousOn (dx P Q i) (common P Q) :=
  ((P.hx_cont i).mono (by rw [T.l.zero]; exact PinMoment.left)).sub
    ((Q.hx_cont i).mono (by rw [T.r.zero]; exact PinMoment.right))
lemma move (i : Fin n) (hs : s ∈ common P Q) (ht : t₀ ∈ common P Q) :
    dx P Q i t₀ - dx P Q i s = ∫ r in s..t₀, dv P Q i r := by
  have x : uIcc s t₀ ⊆ Icc P.t₀ P.t₁ := by rw [T.l.zero]; exact (uIcc_subset_Icc hs ht).trans PinMoment.left
  have y : uIcc s t₀ ⊆ Icc Q.t₀ Q.t₁ := by rw [T.r.zero]; exact (uIcc_subset_Icc hs ht).trans PinMoment.right
  rw [show dv P Q i = fun r => P.v i r-Q.v i r from rfl,
    intervalIntegral.integral_sub ((P.hv_cont i).mono x).intervalIntegrable
      ((Q.hv_cont i).mono y).intervalIntegrable,
    ← P.hx_int i s (x left_mem_uIcc) _ (x right_mem_uIcc),
    ← Q.hx_int i s (y left_mem_uIcc) _ (y right_mem_uIcc)]
  unfold dx; abel

lemma move_pair (i j : Fin n) (hs : s ∈ common P Q) (ht : t₀ ∈ common P Q) :
    dy P Q i j t₀ - dy P Q i j s = ∫ r in s..t₀, dw P Q i j r := by
  have sub := uIcc_subset_Icc hs ht
  unfold dw dy
  rw [intervalIntegral.integral_sub ((vc T i).mono sub).intervalIntegrable
    ((vc T j).mono sub).intervalIntegrable,← move T i hs ht,← move T j hs ht]
  abel

end
end CoulombR3.Section3.Restoration

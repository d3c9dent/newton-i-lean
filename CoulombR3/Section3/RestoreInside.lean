import CoulombR3.Section3.RestoreBalance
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
def radiusFee (B : ExtendedBackground) (p : LocalTestParams) (C M Y N : ℝ) :=
  gain (2*C)*(2*M+2*(B.L0*Y)*hν p N)
def matchFee (B : ExtendedBackground) (p : LocalTestParams) (C M Y N : ℝ) :=
  radiusFee B p C M Y N * C + (2*Y)*hν p N
lemma paid (B : ExtendedBackground) (p : LocalTestParams) (c : 0 ≤ C) (m : 0 ≤ M)
    (y : 0 ≤ Y) (N : ℝ) (hn : 0 ≤ N) :
    0 ≤ radiusFee B p C M Y N ∧ 0 ≤ matchFee B p C M Y N := by
  have := B.hL0
  unfold matchFee radiusFee gain hν
  constructor <;> positivity

lemma matching_point (T : Twin P Q) (fit : duration P Q ≤ B.T)
    (c : 0 ≤ C) (m : 0 ≤ M) (a : 0 ≤ Y)
    (y : Stays P Q i₀ Y) (z : Stays P Q j₀ Y) (ne : i₀ ≠ j₀)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (zero : dy P Q i₀ j₀ s = 0) (start : dw P Q i₀ j₀ s = 0)
    (whole : (∫ u in common P Q, |u-s| * T.K s(i₀,j₀) u) ≤ C)
    (ht : t₀ ∈ window p n (duration P Q) s) :
    ‖dy P Q i₀ j₀ t₀‖ ≤ radiusFee B p C M Y n * |t₀-s| := by
  have nc := B.hL0
  have np : 0 ≤ hν p n := by unfold hν; positivity
  have j : IntegrableOn (fun r => (2:ℝ) • kick P Q i₀ j₀ r) (common P Q) :=
    ((kick_cont T i₀ j₀).integrableOn_compact isCompact_Icc).smul (2:ℝ)
  refine arc (fit.trans B.hT_le_one) hs ht.1 (by positivity : 0 ≤ 2*C)
    (by positivity : 0 ≤ 2*M+2*(B.L0*Y)*hν p n)
    (W:=dw P Q i₀ j₀) (k:=fun u => 2*T.K s(i₀,j₀) u)
    (((vc T i₀).sub (vc T j₀)).integrableOn_compact isCompact_Icc) j
    (continuousOn_const.mul (K_cont T _)) (fun _ h => mul_nonneg (by norm_num) (K_nonneg T _ h))
    (fun _ hx _ hy => move_pair T _ _ hx hy) zero start ?_ ?_ (double_integral whole)
  · intro r hr
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (kick_le T ne hr) (by norm_num)
  intro r hr
  have mem : r ∈ uIcc s t₀ := hr.elim (fun h => h ▸ left_mem_uIcc)
    (fun h => ⟨h.1.le,h.2.le⟩)
  have h₀ := within_window hs ht mem
  refine (bare y z h h' hs h₀.1 start).trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_left (h₀.2.trans (by linarith)) (by positivity)

end
end CoulombR3.Section3.Restoration

import CoulombR3.Section3.RestorePropagate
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

open Replay Reduction.Blocks
open Coordinates.Range
variable {c : Scene H} {η : ℝ} {e : w.Tiny ε} {x y z : H.verts} {j₁ : Sym2 H.verts}
  {s₀ u₀ : ℝ}

def easy (w : Coordinates.Range) (B : ExtendedBackground) (Z D v : ℝ) (k b : ℕ) (n : ℕ) :=
  originCost w B Z k b * (2*(width D n+1)*fraction v n) ≤ 1/2

lemma easy_event (w : Coordinates.Range) (B : ExtendedBackground) (Z : ℝ) (k b : ℕ)
    (dp : 0 < D) (vp : 0 < v) :
    ∀ᶠ n : ℕ in atTop, easy w B Z D v k b n := by
  have op : 0 < originCost w B Z k b := Real.exp_pos _
  have l := eventually_log_mul_rpow_small (by positivity : 0 < 3*v)
    (by positivity : 0 ≤ originCost w B Z k b * (2*(100*D+1))) (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually l,eventually_ge_atTop 3] with n q h
  have a := one_lt_log_of_three_le (show 3 ≤ (n:ℝ) by exact_mod_cast h)
  unfold easy width fraction
  change originCost w B Z k b * (2*(100*D+1))*Real.log n*(n:ℝ)^(-(3*v)) ≤ 1/2 at q
  linarith only [q,mul_nonneg (mul_nonneg op.le (sub_nonneg.mpr a.le))
    (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (-(3*v)))]

def finalCost (w : Coordinates.Range) (B : ExtendedBackground) (Z : ℝ) (k b : ℕ) (C : ℝ) :=
  1+2*originCost w B Z k b*(2*w.g:ℕ)*C

lemma maximum (T : Twin P Q) (x : H.verts) :
    ∃ Y : ℝ, 0 ≤ Y ∧ Held P Q H Y ∧ ∃ y : H.verts, ∃ t ∈ common P Q, err P Q y t = Y := by
  have q (y : H.verts) : ∃ t ∈ common P Q, ∀ r ∈ common P Q, err P Q y r ≤ err P Q y t := by
    obtain ⟨t,h,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr T.ha) (err_c T y)
    exact ⟨t,h,fun _ a => m a⟩
  choose τ a m using q
  obtain ⟨y,_,p⟩ := Finset.exists_max_image Finset.univ (fun y => err P Q y.val (τ y))
    ⟨x,Finset.mem_univ _⟩
  exact ⟨_,phase_nn P Q y (τ y),fun z u hu => (m z u hu).trans (p z (Finset.mem_univ _)),
    y,_,a y,rfl⟩

lemma absorb {H₀ P₀ X q C : ℝ} (h : 0 ≤ X) (p : 0 ≤ P₀)
    (e : H₀*q ≤ 1/2) (b : X ≤ H₀*(q*(P₀+X)+C*P₀)) :
    X ≤ (1+2*H₀*C)*P₀ := by
  linarith only [b,mul_le_mul_of_nonneg_right e (add_nonneg p h)]

end
end CoulombR3.Section3.Restoration

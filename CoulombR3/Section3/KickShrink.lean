import CoulombR3.Section3.KickReach
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

variable {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}


variable {τ : State n → ℝ}

variable (r₁ : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)

open Kick
variable {z₂ : Phases (Ed q) × PhasePoint} {j₀ i₀ : Fin n}
variable (lit : Light w B U M ε d Z D A C k b n)
    (rel : Related o x use v (scene q i v t₀ F₀ S₀) (TreeVolume.radius w H m) P z₂)

variable {L : RoughSpatialField} {F₁ : H.verts → ℝ → R3}
    {Y₁ : ∀ y, RoughLeg (Kick.span B) L.value (F₁ y)}
variable (run₁ : Played B P A C x o v z₂ L F₁ Y₁ ((scene q i v t₀ F₀ S₀).L.anchor x))

def allowance (N : ℝ) := N^(-(1/10:ℝ))

lemma allowance_pos {N : ℝ} (y : 0 < N) : 0 < allowance N :=
  Real.rpow_pos_of_pos y _
lemma allowance_one {N : ℝ} (y : 1 ≤ N) : allowance N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos y (by norm_num)
lemma coef_nn (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) :
    0 < 2+3*slowRad U (sizeR w B) := by
  have u := zero_lt_one.trans_le U.hq
  have r : 0 ≤ sizeR w B := zero_le_one.trans (boundsR _ _).1
  unfold slowRad; positivity
lemma slip_small (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (y : 1 ≤ (n:ℝ)) :
    slip w B U n ≤ (2+3*slowRad U (sizeR w B))*tol n := by
  have p := coef_nn w B U
  unfold slip
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le y
    (by linarith [w.p.hnu_lt,w.hz,w.hu'])) p.le

def Fine (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (Z D : ℝ) (k b n : ℕ) :=
  2*(rise w B Z k b * fees w B U D n) ≤ allowance n ∧ slip w B U n ≤ allowance n

lemma fine_fees (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (Z : ℝ) (dp : 0 < D) (k b : ℕ) :
    ∀ᶠ n : ℕ in atTop, Fine w B U Z D k b n := by
  let a := 2+3*slowRad U (sizeR w B)
  let m : ℝ := 2+2*bulkK0 w.β
  let e := rise w B Z k b
  have ap : 0 < a := coef_nn w B U
  have mp : 0 < m := by unfold m; positivity
  have ep : 0 < e := Real.exp_pos _
  let c := 2*e*(2*(100*D+1)*m+100*D*(4*a))
  have cp : 0 < c := by unfold c; positivity
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    (eventually_log_lt_power (by norm_num : (0:ℝ)<1/40) (show 0 < max c a from cp.trans_le (le_max_left ..)))]
    with n n₃ v
  have p : 3 ≤ (n:ℝ) := by exact_mod_cast n₃
  have y : 1 ≤ (n:ℝ) := by linarith
  have t := slip_small w B U y
  have f := zero_lt_one.trans_le y
  have h := (one_lt_log_of_three_le p).le
  have q := zero_lt_one.trans_le h
  have l : 0 < tol n := Real.rpow_pos_of_pos f _
  have bill : max c a * Real.log n * tol n ≤ allowance n := by
    refine (mul_le_mul_of_nonneg_right v.le l.le).trans_eq ?_
    unfold tol allowance
    rw [←Real.rpow_add f]
    norm_num
  constructor
  · apply le_trans _ bill
    rw [fees,Kick.cost]
    change 2*(e*(2*(100*D*Real.log n+1)*(m*tol n)+(100*D*Real.log n)*(4*slip w B U n))) ≤ _
    calc
      _ ≤ 2*(e*(2*(100*D*Real.log n+Real.log n)*(m*tol n)+
          (100*D*Real.log n)*(4*(a*tol n)))) := by gcongr
      _ = c * Real.log n * tol n := by unfold c; ring
      _ ≤ _ := by gcongr; exact le_max_left ..
  exact t.trans ((mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right ap.le h).trans
    (mul_le_mul_of_nonneg_right (le_max_right c a) q.le)) l.le).trans bill)

end
end CoulombR3.Section3.TreeVolume

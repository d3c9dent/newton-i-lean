import CoulombR3.Section3.VolumeLawControl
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

def discounted (F₀ : Set (Sym2 (Fin n))) (q : Branch H) (use : Set (Ed q)) (e : Ed q) :=
  ¬ lost q e ∧ tagged F₀ q e ∧ e ∉ use

def rebate (w : Coordinates.Range) (F₀ : Set (Sym2 (Fin n))) (q : Branch H)
    (use : Set (Ed q)) (e : Ed q) :=
  if discounted F₀ q use e then slowTax n w.p.nu else 1

def net (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ)
    (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (e : Ed q) :=
  (rebate w F₀ q use e)⁻¹ • laws w B U A q m F₀ use e

def extent (w : Coordinates.Range) (B : ExtendedBackground) := sizeR w B + 4
def ceiling (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) :=
  max 1 (max (FreePin.cost (minR w B) (sizeR w B) B.T / A)
    (FreePin.Z 1 (extent w B) * refCost B.Tbar B.T (extent w B)))
def constant (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) :=
  max 1 (max (FreePin.Cden (minR w B) (sizeR w B) B.Tbar B.T A) (FreePin.Z 1 (extent w B)))

lemma extent_pos (w : Coordinates.Range) (B : ExtendedBackground) :
    0 < extent w B := by
  have h : 1 ≤ sizeR w B := (boundsR ..).1
  unfold extent; linarith

lemma refund (p : 0 < (n:ℝ)) (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n)))
    (use : Set (Ed q)) (e : Ed q) :
    laws w B U A q m F₀ use e = rebate w F₀ q use e • net w B U A q m F₀ use e := by
  have a : rebate w F₀ q use e ≠ 0 := by
    rw [rebate]; split
    · exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos p _)).ne'
    simp
  have b : rebate w F₀ q use e ≠ ⊤ := by
    unfold rebate slowTax; split <;> simp
  rw [net,smul_smul,ENNReal.mul_inv_cancel a b,one_smul]

def UniformFees (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (n : ℕ) :=
  ∀ {H : Full n} (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n)))
    (use : Set (Ed q)) (e : Ed q),
    TreeVolume.Control B.Tbar B.T (extent w B) (ceiling w B A) (constant w B A * Real.log n ^ 3)
      (net w B U A q m F₀ use e)

theorem uniform_fees (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (ap : 0 < A) : ∀ᶠ n in atTop, UniformFees w B U A n := by
  have r : 1 ≤ sizeR w B := (boundsR ..).1
  have c : 0 < minR w B := (boundsR ..).2
  have x := slowRad_pos U (zero_lt_one.trans_le r)
  have d := extent_pos w B
  have z : 15*w.p.nu ≤ 2/3 := by linarith [w.p.hnu_lt,w.hz,w.hu']
  have h := control_slow B.hT B.hTbar x d w.p.hnu_pos z
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((h.and (eventually_ge_atTop (3:ℝ))).and (eventually_ge_atTop (minR w B)))]
    with n hh H q m F₀ use e
  obtain ⟨⟨s,t⟩,l⟩ := hh
  have f := (one_lt_log_of_three_le t).le
  have a : 1 ≤ constant w B A := le_max_left ..
  have k : constant w B A ≤ constant w B A * Real.log n ^ 3 :=
    le_mul_of_one_le_right (zero_le_one.trans a) (one_le_pow₀ f)
  by_cases y : lost q e
  · simp only [net,laws,pinLaw,rebate,discounted,y,not_true_eq_false,false_and,↓reduceIte,
      inv_one,one_smul,tariff]
    exact (control_bridge t r (radius_small (by linarith : 1 ≤ (n:ℝ)) w H m).1 B.hTbar B.hT).weaken
      d le_rfl ((le_max_right ..).trans (le_max_right ..))
      (((le_max_right ..).trans (le_max_right ..)).trans k)
  by_cases v : tagged F₀ q e ∧ e ∉ use
  · simp only [net,laws,pinLaw,rebate,discounted,y,v,not_false_eq_true,true_and,↓reduceIte,tariff]
    exact s.weaken d le_rfl (le_max_left ..) (a.trans k)
  simp only [net,laws,pinLaw,rebate,discounted,y,v,not_false_eq_true,true_and,↓reduceIte,
    inv_one,one_smul,tariff]
  have b := control_free t c r ((div_le_one (by linarith : 0 < (n:ℝ))).mpr l) B.hTbar B.hT ap
  exact b.weaken d (by unfold extent; linarith) ((le_max_left ..).trans (le_max_right ..))
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..))
      (pow_nonneg (zero_le_one.trans f) _))

end
end CoulombR3.Section3.TreeVolume

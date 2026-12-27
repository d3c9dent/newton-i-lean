import CoulombR3.Section3.VolumeSmall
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

lemma top_pos (w : Coordinates.Range) : 0 < Restoration.top w := by
  unfold Restoration.top; exact div_pos w.p.hnu_pos (by norm_num)

lemma radius_small (p : 1 ≤ (n:ℝ)) (w : Coordinates.Range) (H : Full n) (m : Mode H) :
    (n:ℝ)⁻¹ ≤ radius w H m ∧ radius w H m ≤ (n:ℝ)^(-(1/3:ℝ)) := by
  have pn : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one p
  rw [radius,boxScaleP0_eq_rpow pn,←Real.rpow_neg_one]
  have k := coarse_bounds w H m
  exact ⟨Real.rpow_le_rpow_of_exponent_le p (by linarith [top_pos w]),
    Real.rpow_le_rpow_of_exponent_le p (by linarith [w.hz,w.hu'])⟩

lemma distance {N r y C h : ℝ} (p : 1 ≤ N) (r₀ : 0 < r) (c : 0 ≤ C)
    (f : r⁻¹ ^ 2 ≤ C * N * Real.log N * y)
    (g : C * Real.log N ≤ N^h) (z : y ≤ N^h) :
    N^(-(1/2:ℝ)-h) ≤ r := by
  have pn : 0 < N := by linarith
  have a : r⁻¹ ^ 2 ≤ (N^(1/2+h))^2 := by
    calc
      _ ≤ _ := f
      _ = (C * Real.log N) * N * y := by ring
      _ ≤ (C * Real.log N) * N * N^h := by
        have := Real.log_nonneg p
        gcongr
      _ ≤ N^h * N * N^h := by gcongr
      _ = _ := by
        rw [←Real.rpow_mul_natCast pn.le,← Real.rpow_add_one pn.ne',←Real.rpow_add pn]
        push_cast; ring_nf
  rw [show -(1/2:ℝ) - h = -(1/2+h) by ring,Real.rpow_neg pn.le]
  exact (inv_le_comm₀ (by positivity) r₀).mpr (le_of_sq_le_sq a (by positivity))

def TraceOK (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n : ℕ) :=
  bulkTraceConst B.toVlasovBackground w.β * A * Real.log n ≤ (n:ℝ)^Restoration.top w

lemma trace_ok (w : Coordinates.Range) (B : ExtendedBackground) (ap : 0 < A) :
    ∀ᶠ n in atTop, TraceOK w B A n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_log_lt_power
    (top_pos w) (mul_pos (bulkTraceConst_pos B.toVlasovBackground w.β) ap))] with n h
  exact h.le

include r₁ in
lemma Realizes.bridge_floor (tiny : w.Tiny ε) (bound : Bounded w B A n)
    (p : TraceOK w B A n) (ap : 0 < A) (o : Orientation q) (j : Ed q)
    (h : lost q j) {s : ℝ} (u : s ≤ P.t₁) :
    (n:ℝ)^(-(1/2:ℝ)-coarse w H m) ≤ P.r (o.child j) (o.father j) (pin s) := by
  have r := r₁.range bound o j s u
  have a : 1 ≤ P.N := by
    obtain ⟨hn,_⟩ := r₁.pay.2
    rw [r₁.physical_copy.size]; exact_mod_cast (by omega : 1 ≤ n)
  have ph := r₁.physical_copy
  rw [←ph.size]
  refine (Real.rpow_le_rpow_of_exponent_le a (show - (1/2:ℝ) - coarse w H m ≤
    - (1/2:ℝ) - Restoration.top w by linarith [(coarse_bounds w H m).1])).trans ?_
  exact distance a (lt_of_lt_of_le
    (div_pos (boundsR _ _).2 P.hN) r.phase.1) (mul_pos (bulkTraceConst_pos ..) ap).le
      r.trace (by rw [ph.size]; exact p) (r₁.small tiny ap o j h)

end
end CoulombR3.Section3.TreeVolume

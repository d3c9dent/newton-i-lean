import CoulombR3.Section3.CoarsePoint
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

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable (fld : Kick.Field B L) (h : Marked B P A o σ) (fix₁ : IndexFit o v z₂ p)
    (fine₁ : Fine w B U Z D k b n) (acc : Accurate w B A P) (cp : 1 ≤ C)
    (base : p x = 0)

def brush (N : ℝ) := roughDelta N ^ (150:ℝ)

lemma brush_ge {N : ℝ} (h : 1 ≤ N) : allowance N ≤ brush N := by
  unfold brush roughDelta
  rw [←Real.rpow_mul (zero_le_one.trans h)]
  exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

lemma brush_pos {N : ℝ} (h : 1 ≤ N) : 0 < brush N :=
  (allowance_pos (zero_lt_one.trans_le h)).trans_le (brush_ge h)

lemma vel_scale {i j : Fin n} {R : ℝ} (r : 1 ≤ R) (b : ‖P.vRel i j s‖ ≤ R) :
    ‖P.vRel i j s‖ ≤ R*P.qScale i j s := by
  unfold GroupSystem.qScale
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans r)]
  have e : 0 ≤ P.r i j s := norm_nonneg _
  have v : 0 ≤ (Real.sqrt (P.N * P.r i j s))⁻¹ := by positivity
  exact le_min (by simpa using b)
    ((show ‖P.vRel i j s‖ ≤ P.r i j s+‖P.vRel i j s‖+_ from by linarith).trans
      (le_mul_of_one_le_left (by positivity) r))

include r₁ lit in
lemma Realizes.shear_pin (o : Orientation q) (j : Ed q)
    (g : -P.pulseInitialWindow (o.child j) (o.father j) B.Tbar ≤ v j) :
    ‖(truth o v P j).1‖ ≤
      (1+sizeR w B)*P.r (o.child j) (o.father j) (pin (v j)) := by
  let r := P.r (o.child j) (o.father j)
  let Q := P.qScale (o.child j) (o.father j)
  let u := P.vRel (o.child j) (o.father j)
  let t := pin (v j)
  have qp : 0 < Q t :=
    (Real.rpow_pos_of_pos P.hN _).trans_le (r₁.range lit.view.bound o j _ (r₁.clock j).2).lower
  have rp : 0 ≤ r t := norm_nonneg _
  have a : |min (v j) 0| * Q t ≤ r t := by
    rcases le_total (v j) 0 with b|b
    · rw [min_eq_left b,abs_of_nonpos b]
      apply (le_div_iff₀ qp).mp
      have ht : t = 0 := max_eq_right b
      rw [ht]
      exact (neg_le.mp g).trans (min_le_right ..)
    rwa [min_eq_right b,abs_zero,zero_mul]
  have c : 1 ≤ sizeR w B := (boundsR _ _).1
  have e : ‖u t‖ ≤ sizeR w B * Q t :=
    vel_scale c (r₁.range lit.view.bound o j _ (r₁.clock j).2).phase.2.2
  have k : ‖min (v j) 0 • u t‖ ≤ sizeR w B * r t := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left a (zero_le_one.trans c))
  change ‖(phaseDiff P (o.child j) (o.father j) t).1 + min (v j) 0 • u t‖ ≤ (1+sizeR w B)*r t
  rw [add_mul,one_mul]
  exact (norm_add_le ..).trans (add_le_add le_rfl k)

include r₁ lit rel fine₁ cp in
lemma Realizes.shifted (j : Ed q) (d₁ : d ≤ 1/100)
    (a : Seen B A P (o.child j) (o.father j)) (g : PointCheck B A d P v j) :
    ‖(z₂.1 j).1‖ ≤ budget w B C*brush n := by
  have nn : 1 ≤ (n:ℝ) := by have t := lit.view.chart.large; exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨r,h⟩ := r₁.near_pin lit o j d₁ a g
  have d : ‖(z₂.1 j).1-(truth o v P j).1‖ ≤ brush n :=
    (norm_fst_le (z₂.1 j-truth o v P j)).trans
      (((r₁.crossing lit rel j).trans fine₁.2).trans (brush_ge nn))
  have v₁ : 1 ≤ sizeR w B := (boundsR _ _).1
  have l := (r₁.shear_pin lit o j h).trans
    (mul_le_mul_of_nonneg_left (r.trans ((under nn).trans (brush_ge nn))) (by linarith))
  apply (norm_le_norm_sub_add _ (truth o v P j).1).trans
  apply (add_le_add d l).trans
  rw [←one_add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold budget; linarith [B.hL0]) (brush_pos nn).le

end
end CoulombR3.Section3.TreeVolume

import CoulombR3.Section3.CoarseHit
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

def PointCheck (B : ExtendedBackground) (A d : ℝ) (P : GroupSystem n)
    (v : Times q) (j : Ed q) :=
  ∀ hn : 3 ≤ n, ∀ hc : P.cls = fun _ => 0,
    let e := labels hn hc (label q j)
    Pins.scaleAt e (v j) ≤ Pins.scaleBudget P.N d (Pins.weight B A e)

lemma cap_point {N a : ℝ} (n₁ : 1 ≤ N) (d₁ : d ≤ 1/100) (u : N^(-alpha0) ≤ a) :
    Pins.scaleBudget N d a ≤ here N ^ 2 := by
  have np : 0 < N := by linarith
  unfold Pins.scaleBudget here
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos np _) u
      (show (-1/2:ℝ) ≤ 0 by norm_num)) (by positivity : 0 ≤ N^(-1/2+d))) ?_
  rw [←Real.rpow_mul np.le,←Real.rpow_add np,←Real.rpow_mul_natCast np.le]
  apply Real.rpow_le_rpow_of_exponent_le n₁
  norm_num [alpha0,beta0,gamma0]
  linarith

include r₁ lit in
lemma Realizes.near_pin (o : Orientation q) (j : Ed q) (d₁ : d ≤ 1/100)
    (a : Seen B A P (o.child j) (o.father j)) (g : PointCheck B A d P v j) :
    P.r (o.child j) (o.father j) (pin (v j)) ≤ here n ∧
    -P.pulseInitialWindow (o.child j) (o.father j) B.Tbar ≤ v j := by
  obtain ⟨_,hn,hc,_,_⟩ := r₁.pay
  have r := g hn hc
  dsimp only at r
  have b := embedded (edges_iff.mpr (edgeSet_mono r₁.span.2.1 j.property))
  have mm : v j ∈ Pins.domain B (labels hn hc (label q j)) := by
    obtain ⟨t,x,h₀,h₁,_,_,p⟩ := r₁
    rw [←congrFun x j]
    exact (p.valid.time _ b).1
  rw [label_name o,physical_price r₁.prefixes hn hc (lit.view.chart.restore H m).choose_spec.ap (o.ne j),
    r₁.physical_copy.size] at r
  rw [label_name o] at mm
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  apply And.intro
  · apply small_dist P _ _ _ h₁
    have z := r.trans (cap_point h₁ d₁ a)
    simp only [Pins.scaleAt] at z
    rw [min_eq_left (show max (v j) 0 ≤ P.t₁ from (r₁.timing j).2.2.2)] at z
    rcases Sym2.eq_iff.mp (labels_spec hn hc s((o.child j).val,(o.father j).val)
      (by simpa using o.ne j)) with f|f
    · rwa [f.1,f.2] at z
    rwa [f.1,f.2,P.r_symm (o.father j) (o.child j),P.qScale_symm (o.father j) (o.child j)] at z
  have u := mm.1
  rcases Sym2.eq_iff.mp (labels_spec hn hc s((o.child j).val,(o.father j).val)
    (by simpa using o.ne j)) with f|f
  · rwa [f.1,f.2] at u
  rwa [f.1,f.2,GroupSystem.pulseInitialWindow,P.r_symm (o.father j) (o.child j),
    P.qScale_symm (o.father j) (o.child j)] at u

end
end CoulombR3.Section3.TreeVolume

import CoulombR3.Section3.AnchorResponse
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

variable {Z₁ Z₂ : ℝ → Pair} {I₁ : Set ℝ} {z₁ : R3} {Δ : ℝ}

def pos (x : Pair) : PhasePoint := (x.1.1,x.2.1)
def speed (x : Pair) : PhasePoint := (x.1.2,x.2.2)
def external (B : ExtendedBackground) (t : ℝ) (z : PhasePoint) : PhasePoint :=
  (B.E t z.1,B.E t z.2)
def drift (B : ExtendedBackground) (N t : ℝ) (x : Pair) : PhasePoint :=
  external B t (pos x) + (pairForce N (sep x), -pairForce N (sep x))
def slide (z : R3) (x : Pair) : Pair := ((x.1.1+z,x.1.2),(x.2.1+z,x.2.2))
def strength (B : ExtendedBackground) (N : ℝ) (x : Pair) := B.L0 + 36*(N*‖sep x‖^3)⁻¹

lemma translate (x : Pair) (z : R3) : sep (slide z x) = sep x := by simp [sep,slide]
lemma pos_dist (x y : Pair) : ‖pos x - pos y‖ ≤ ‖x-y‖ :=
  max_le ((norm_fst_le ((x-y).1)).trans (norm_fst_le (x-y))) ((norm_fst_le ((x-y).2)).trans (norm_snd_le (x-y)))
lemma speed_dist (x y : Pair) : ‖speed x - speed y‖ ≤ ‖x-y‖ :=
  max_le ((norm_snd_le ((x-y).1)).trans (norm_fst_le (x-y))) ((norm_snd_le ((x-y).2)).trans (norm_snd_le (x-y)))
lemma dist_bound (h : ‖pos x-pos y‖ ≤ M) (g : ‖speed x-speed y‖ ≤ M) : ‖x-y‖ ≤ M :=
  max_le (max_le ((norm_fst_le (pos x - pos y)).trans h) ((norm_fst_le (speed x - speed y)).trans g))
    (max_le ((norm_snd_le (pos x - pos y)).trans h) ((norm_snd_le (speed x - speed y)).trans g))
lemma slide_dist (x : Pair) (z : R3) : ‖slide z x - x‖ ≤ ‖z‖ := by
  apply dist_bound <;> simp [pos,slide,speed,Prod.norm_def]
lemma sep_dist (x y : Pair) : ‖sep x-sep y‖ ≤ 2*‖pos x-pos y‖ := by
  rw [sep,sep,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (norm_fst_le (pos x-pos y)) (norm_snd_le (pos x-pos y)))

lemma external_lip (B : ExtendedBackground) (t : ℝ) (x y : PhasePoint) :
    ‖external B t x - external B t y‖ ≤ B.L0*‖x-y‖ :=
  max_le ((B.hE_lip_global ..).trans (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) B.hL0))
    ((B.hE_lip_global ..).trans (mul_le_mul_of_nonneg_left (norm_snd_le (x-y)) B.hL0))

lemma drift_lip (p : 0 < N) (nz : 0 < ‖sep y‖)
    (l : ‖sep x-sep y‖ ≤ ‖sep y‖/2) (B : ExtendedBackground) (t : ℝ) :
    ‖drift B N t x - drift B N t y‖ ≤ strength B N y * ‖pos x-pos y‖ := by
  have b : ‖sep y‖/2 ≤ ‖sep x‖ := by
    rw [norm_sub_rev] at l
    linarith [norm_le_norm_sub_add (sep y) (sep x)]
  have a : 0 < ‖sep x‖ := (by positivity : 0 < ‖sep y‖/2).trans_le b
  have q : (N*‖sep x‖^3)⁻¹ ≤ 8*(N*‖sep y‖^3)⁻¹ := by
    refine (inv_anti₀ (by positivity : 0 < N*(‖sep y‖/2)^3) (by gcongr)).trans_eq ?_
    field_simp; norm_num
  have m : secantKernel 2 N ‖sep x‖ ‖sep y‖ ≤ 18*(N*‖sep y‖^3)⁻¹ :=
    (amgm p a nz).trans (by linarith only [q])
  rw [drift,drift,add_sub_add_comm,strength,add_mul]
  refine (norm_add_le ..).trans (add_le_add (external_lip ..) ?_)
  simp only [Prod.mk_sub_mk,neg_sub_neg,Prod.norm_def,norm_sub_rev (pairForce N (sep y)),max_self]
  rw [pairForce,pairForce,← smul_sub]
  refine (norm_coulombK_sub_le p (norm_pos_iff.mp a) (norm_pos_iff.mp nz)).trans ?_
  exact (mul_le_mul m (sep_dist x y) (norm_nonneg _) (by positivity)).trans_eq (by rw [Prod.norm_def];ring)

structure Approx (B : ExtendedBackground) (N T Y : ℝ) (Z : ℝ → Pair) : Prop where
  c : ContinuousOn Z (Icc 0 T)
  fit : T ≤ B.T
  nz : ∀ u ∈ Icc 0 T, 0 < ‖sep (Z u)‖
  dx : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, pos (Z v)-pos (Z u) = ∫ w in u..v, speed (Z w)
  dv : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
    ‖speed (Z v)-speed (Z u) - ∫ w in u..v, drift B N w (Z w)‖ ≤ Y

end
end CoulombR3.Section3.Anchor

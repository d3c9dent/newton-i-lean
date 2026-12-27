import CoulombR3.Section3.AnchorOrdinary
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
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

variable (pr : r.Prefixes B A P) (ok : VelocityTest.Scale r B A P)
    (num : Spread.Numbers r θ η)

variable (size : P.N = n) (profile : U.fits e G₁) (fit : P.t₁ ≤ B.T)

variable (good : Calm r B U bM n) (bm : 0 ≤ bM)
   (small₁ : IsSmall P B A e.left e.right) (small₂ : IsSmall P B A e.right e.left)
   (hs : s ∈ Icc 0 P.t₁) (near : |s-G₁.tau| ≤ bM*G₁.h)
   (slow : G₁.Q ≤ slowScale P.N r.p.nu)
   (bd : ‖recorded P e.left e.right s‖ ≤ sizeR r B)
   (start : ‖x - recorded P e.left e.right s‖ ≤ primary n)
   (common : sep x = sep (recorded P e.left e.right s))

lemma id_curve (B : ExtendedBackground) (e : LocalEdge P) (size : P.N = n) (u : ℝ) :
    strength B n (recorded P e.left e.right u) = curve B e u := by
  rw [strength,curve,cubic,size];rfl

include good size profile pr ok num small₁ small₂ hs slow bd start in
theorem slow_pair (hn : 3 ≤ n) (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
    ‖run B n (sourceCap B r U) s x t - recorded P e.left e.right t‖ ≤
      primary n + slowFee B U * penalty r n * primary n := by
  let T := recorded P e.left e.right
  let X := run B n (sourceCap B r U) s x
  let w := slowFee B U * penalty r n * primary n
  have pn := zero_lt_one.trans_le good.pn
  have p₀ : 1 ≤ P.N := by rw [size];exact good.pn
  have b₁ : 0 < primary n := Rp _ pn
  have l := truth pr ok num hn e small₁ small₂
  have a := run_approx (initial_safe size profile good hs bd start (.inr slow)) l.fit hs
  have init : X s = x := begin_at (Icc_subset_Icc_right l.fit hs) _ _ _
  have po : ‖pos (X s)-pos (T s)‖ ≤ primary n := by rw [init];exact (pos_dist ..).trans start
  have ve : ‖speed (X s)-speed (T s)‖ ≤ primary n := by rw [init];exact (speed_dist ..).trans start
  have p := penalty_one r good.pn
  have nn := zero_le_one.trans p
  have wn : 0 ≤ w := mul_nonneg (mul_nonneg (slowFee_nn B U) nn) b₁.le
  have cp := first_nn B U le_rfl
  have mp := priceSlow_nn B U
  have m : ∀ y ∈ Icc 0 P.t₁, ‖pos (X y)-pos (T y)‖ ≤ primary n + w*|y-s| ∧
      ‖speed (X y)-speed (T y)‖ ≤ w := by
    refine response_bounds a l pn hs cp (due_nn r pn) po (τ:=G₁.tau)
      ?_ (.inr ⟨mul_nonneg mp nn,?_,?_⟩) ?_
    · intro u hu
      change (∫ y in uIcc s u, |y-G₁.tau| * strength B n (recorded P e.left e.right y)) ≤ _
      simp_rw [id_curve B e size]
      exact first_cost profile l.fit le_rfl G₁.htau (by simp) hs hu
    · intro u hu
      change (∫ y in uIcc s u, strength B n (recorded P e.left e.right y)) ≤ _
      simp_rw [id_curve B e size]
      have q := curve_slow profile l.fit p₀ slow hs hu
      rw [size] at q
      exact q
    · have c : 0 ≤ Restoration.multiplier (firstCost B U 0) := by
        unfold Restoration.multiplier;positivity
      have j : 1+priceSlow B U*penalty r n ≤ (1+priceSlow B U)*penalty r n := by linarith
      have u : ‖speed (X s)-speed (T s)‖+due r n+primary n ≤ 3*primary n := by
        linarith [good.rem]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left j c) u
        (by positivity [due_nn r pn]) (by positivity)).trans_eq ?_
      unfold w slowFee
      ring
    intro u hu
    have d := duration (Icc_subset_Icc_right l.fit hs) (Icc_subset_Icc_right l.fit hu)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_right wn d))
      (by norm_num : (0:ℝ) ≤ 4)) (ample size profile good slow hu)
  have d := duration (Icc_subset_Icc_right l.fit hs) (Icc_subset_Icc_right l.fit ht)
  exact dist_bound ((m _ ht).1.trans (add_le_add le_rfl (mul_le_of_le_one_right wn d)))
    ((m _ ht).2.trans (le_add_of_nonneg_left b₁.le))

end
end CoulombR3.Section3.Anchor

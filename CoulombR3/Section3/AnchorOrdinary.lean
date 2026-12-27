import CoulombR3.Section3.AnchorSetup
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

lemma same_slide (h : sep x = sep y) :
    pos x = pos (slide (x.1.1-y.1.1) y) := by
  apply Prod.ext
  · simp [pos,slide]
  change x.2.1 = y.2.1+(x.1.1-y.1.1)
  have g : x.1.1-y.1.1 = x.2.1-y.2.1 := by
    rw [←sub_eq_zero,sub_sub_sub_comm]
    exact sub_eq_zero.mpr h
  rw [g,add_sub_cancel]

include good bm size profile pr ok num small₁ small₂ hs near bd start common in
theorem ordinary (hn : 3 ≤ n) :
    let Z := run B n (sourceCap B r U) s x
    let T := recorded P e.left e.right
    let W := normalFee B U bM * primary n
    ∀ t ∈ Icc 0 P.t₁, ‖sep (Z t) - sep (T t)‖ ≤ 2*W*|t-s| ∧
      ‖Z t - T t‖ ≤ W+primary n := by
  intro Z T W₀
  have pn := zero_lt_one.trans_le good.pn
  have b₁ : 0 < primary n := Rp _ pn
  have l := truth pr ok num hn e small₁ small₂
  have a := run_approx (initial_safe size profile good hs bd start (.inl common)) l.fit hs
  let g := x.1.1 - (T s).1.1
  let X := fun t => slide g (T t)
  have d : ‖g‖ ≤ primary n := (norm_fst_le (x.1 - (T s).1)).trans
    ((norm_fst_le (x - T s)).trans start)
  have init : Z s = x := begin_at (Icc_subset_Icc_right l.fit hs) _ _ _
  have eq : pos (Z s) = pos (X s) := by rw [init];exact same_slide common
  have vel : ‖speed (Z s)-speed (X s)‖ ≤ primary n := by
    rw [init]
    exact (speed_dist x (T s)).trans start
  have wn := mul_nonneg (normalFee_nn B U bm) b₁.le
  have fee : 0 ≤ due r n + B.L0*‖g‖ :=
    add_nonneg (due_nn r pn) (mul_nonneg B.hL0 (norm_nonneg _))
  have bound : ∀ t ∈ Icc 0 P.t₁, ‖pos (Z t)-pos (X t)‖ ≤ 0+W₀*|t-s| ∧
      ‖speed (Z t)-speed (X t)‖ ≤ W₀ := by
    refine response_bounds (M:=0) a (l.translated g) pn hs (first_nn B U bm) fee
      (by rw [eq,sub_self,norm_zero])
      (τ:=s) ?_ (.inl ⟨eq,rfl,?_⟩) ?_
    · intro t ht
      change (∫ u in uIcc s t, |u-s| * strength B n (slide g (recorded P e.left e.right u))) ≤ _
      simp_rw [curve_eq B e size]
      exact first_cost profile l.fit bm hs near hs ht
    · have h : 0 ≤ Coordinates.gain (firstCost B U bM) := by
        unfold Coordinates.gain;positivity [first_nn B U bm]
      unfold W₀ normalFee
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h
      change ‖speed (Z s)-speed (X s)‖ + _ ≤ _
      linarith [good.rem,mul_le_mul_of_nonneg_left d B.hL0]
    intro t ht
    rw [translate,zero_add]
    exact fast_room size profile good bm near ht
  intro t ht
  obtain ⟨u,v⟩ := bound _ ht
  rw [zero_add] at u
  have len := duration (Icc_subset_Icc_right l.fit hs) (Icc_subset_Icc_right l.fit ht)
  refine ⟨?_,(norm_sub_le_norm_sub_add_norm_sub _ (X t) _).trans (add_le_add
    (dist_bound (u.trans (mul_le_of_le_one_right wn len)) v) ((slide_dist _ _).trans d))⟩
  have f := sep_dist (Z t) (X t)
  unfold X at f
  rw [translate] at f
  linarith

end
end CoulombR3.Section3.Anchor

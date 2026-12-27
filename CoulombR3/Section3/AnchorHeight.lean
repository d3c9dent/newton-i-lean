import CoulombR3.Section3.AnchorEnergy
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

def height (N : ℝ) (x : Pair) := Real.sqrt (1 + hamiltonian N x)
lemma hpos (p : 0 < N) (x : Pair) : 0 < 1 + hamiltonian N x := by
  unfold hamiltonian; positivity
lemma hsq (p : 0 < N) (x : Pair) : height N x ^2 = 1+hamiltonian N x :=
  Real.sq_sqrt (hpos p x).le
lemma speeds (p : 0 < N) (x : Pair) :
    ‖x.1.2‖ ≤ 2*height N x ∧ ‖x.2.2‖ ≤ 2*height N x := by
  have h := hsq p x
  unfold hamiltonian at h
  have q : 0 ≤ N⁻¹ * ‖sep x‖⁻¹ := by positivity
  have u : 0 ≤ height N x := Real.sqrt_nonneg _
  constructor
  · nlinarith [sq_nonneg (2 * height N x + ‖x.1.2‖),sq_nonneg ‖x.2.2‖,norm_nonneg x.1.2]
  · nlinarith [sq_nonneg (2 * height N x + ‖x.2.2‖),sq_nonneg ‖x.1.2‖,norm_nonneg x.2.2]

lemma slope (p : 0 < N) (B : ExtendedBackground) (t : ℝ) (x : Pair) :
    ‖work B t x / (2 * height N x)‖ ≤ 2*B.Emax := by
  have u : 0 < height N x := Real.sqrt_pos.mpr (hpos p x)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2 * height N x)]
  apply (div_le_iff₀ (by positivity)).mpr
  obtain ⟨m,l⟩ := speeds p x
  apply (abs_add_le ..).trans
  have w (z : PhasePoint) (h : ‖z.2‖ ≤ 2 * height N x) :
      |inner ℝ z.2 (B.E t z.1)| ≤ 2 * height N x * B.Emax :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul h (B.hE_bound_global ..)
      (norm_nonneg _) (by positivity))
  linarith only [w x.1 m,w x.2 l]

lemma height_change (p : 0 < N) (d : ∀ u ∈ uIcc s t, Differential B N X u)
    (ne : ∀ u ∈ uIcc s t, 0 < ‖sep (X u)‖) :
    ‖height N (X t) - height N (X s)‖ ≤ 2*B.Emax * |t-s| :=
  (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun u => height N (X u)) (f':=fun u => work B u (X u) / (2*height N (X u)))
    (fun u h => (((energy_deriv (d u h) (ne u h)).const_add 1).sqrt
      (hpos p (X u)).ne').hasDerivWithinAt)
    (fun u _ => slope p _ u _) left_mem_uIcc right_mem_uIcc

lemma bootstrap {g : ℝ → ℝ} (hs : s ∈ Icc a₀ t₁) (c : ContinuousOn g (Icc a₀ t₁))
    (p : g s < 0)
    (step : ∀ t ∈ Icc a₀ t₁, (∀ u ∈ uIcc s t, g u ≤ 0) → g t < 0) :
    ∀ t ∈ Icc a₀ t₁, g t < 0 := by
  intro t ht
  by_contra! bad
  let D := {t ∈ Icc a₀ t₁ | g t = 0}
  have m : (0:ℝ) ∈ uIcc (g s) (g t) := by rw [uIcc_of_le (p.le.trans bad)];exact ⟨p.le,bad⟩
  obtain ⟨b,hb,hg⟩ := intermediate_value_uIcc (c.mono (uIcc_subset_Icc hs ht)) m
  have k : IsCompact D := isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=(0:ℝ)))) (fun _ h => h.1)
  obtain ⟨v,hv,min⟩ := k.exists_isMinOn ⟨b,uIcc_subset_Icc hs ht hb,hg⟩
    (continuous_id.sub (continuous_const (y:=s))).abs.continuousOn
  refine hv.2.not_lt (step _ hv.1 ?_)
  intro u hu
  by_contra! g₀
  have hu' := uIcc_subset_Icc hs hv.1 hu
  have m : (0:ℝ) ∈ uIcc (g s) (g u) := by rw [uIcc_of_le (p.le.trans g₀.le)];exact ⟨p.le,g₀.le⟩
  obtain ⟨w,hw,z⟩ := intermediate_value_uIcc (c.mono (uIcc_subset_Icc hs hu')) m
  have le : |v-s| ≤ |w-s| := min (show w ∈ D from ⟨uIcc_subset_Icc hs hu' hw,z⟩)
  have nu : u ≠ v := fun h => (h ▸ g₀ : 0 < g v).ne' hv.2
  rcases le_total s v with l|l
  · rw [uIcc_of_le l] at hu
    rw [uIcc_of_le hu.1] at hw
    rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr hw.1)] at le
    exact nu (by linarith [hu.2,hw.2])
  · rw [uIcc_of_ge l] at hu
    rw [uIcc_of_ge hu.2] at hw
    rw [abs_of_nonpos (sub_nonpos.mpr l),abs_of_nonpos (sub_nonpos.mpr hw.2)] at le
    exact nu (by linarith [hu.1,hw.1])

end
end CoulombR3.Section3.Anchor

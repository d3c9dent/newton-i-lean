import CoulombR3.Section3.AnchorEnvelope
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

def curve (B : ExtendedBackground) (e : LocalEdge P) (u : ℝ) :=
  B.L0+36*cubic e u

lemma curve_eq (B : ExtendedBackground) (e : LocalEdge P) (size : P.N = n) (u : ℝ) (l : R3) :
    strength B n (slide l (recorded P e.left e.right u)) = curve B e u := by
  rw [strength,translate,curve,cubic,size];rfl

lemma curve_cost {g : ℝ → ℝ} (fit : P.t₁ ≤ B.T) (ph : P.t₀ = 0) (e : LocalEdge P)
    (h : ContinuousOn g (Icc 0 P.t₁)) (h₁ : ∀ t ∈ Icc 0 P.t₁, g t ∈ Icc 0 1)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    (∫ w in uIcc s t, g w * curve B e w) ≤
      B.L0+36*∫ w in Icc 0 P.t₁, g w * cubic e w := by
  have c := cubic_cont e ph
  have m := uIcc_subset_Icc hs ht
  have h₂ : IntegrableOn (fun u => g u * cubic e u) (Icc 0 P.t₁) := (h.mul c).integrableOn_Icc (μ:=volume)
  have u : IntegrableOn (fun u => g u * curve B e u) (Icc 0 P.t₁) := (h.mul (continuousOn_const.add (continuousOn_const.mul c)) :
    ContinuousOn (fun u => g u * curve B e u) (Icc 0 P.t₁)).integrableOn_Icc (μ:=volume)
  have ic : IntegrableOn (fun _ : ℝ => B.L0) (Icc 0 P.t₁) := continuousOn_const.integrableOn_Icc
  have a : IntegrableOn (fun u => B.L0+36*(g u*cubic e u)) (Icc 0 P.t₁) :=
    ic.add (h₂.const_mul _)
  refine (setIntegral_mono_set u (ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => mul_nonneg
    (h₁ t ht).1 (add_nonneg B.hL0 (mul_nonneg (by norm_num) (cubic_nonneg ph ht))))) (Eventually.of_forall (fun _ => @m _))).trans ?_
  refine (setIntegral_mono_on u a measurableSet_Icc (fun t m => ?_)).trans ?_
  · rw [curve,mul_add,mul_left_comm (g t) 36]
    exact add_le_add (mul_le_of_le_one_left B.hL0 (h₁ t m).2) le_rfl
  rw [integral_add ic (h₂.const_mul (36:ℝ)),
    integral_const_mul,setIntegral_const,Real.volume_real_Icc_of_le (hs.1.trans hs.2),
    smul_eq_mul,sub_zero]
  exact add_le_add (mul_le_of_le_one_left B.hL0 (fit.trans B.hT_le_one)) le_rfl

def firstCost (B : ExtendedBackground) (U : Pins.Calibration) (bM : ℝ) :=
  B.L0+36*((U.c^3)⁻¹*(1+bM)*U.Θ)

lemma first_nn (B : ExtendedBackground) (U : Pins.Calibration) (bm : 0 ≤ bM) :
    0 ≤ firstCost B U bM := by unfold firstCost;positivity [B.hL0,U.hc,U.ht]

include profile fit in
lemma first_cost (bm : 0 ≤ bM) (htau : τ ∈ Icc 0 P.t₁) (near : |τ-G₁.tau| ≤ bM*G₁.h)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    (∫ u in uIcc s t, |u-τ| * curve B e u) ≤ firstCost B U bM := by
  have h := curve_cost (g:=fun t => |t-τ|) fit G₁.h0 e (continuousOn_id.sub continuousOn_const).abs
    (fun t m => ⟨abs_nonneg _,duration (Icc_subset_Icc_right fit htau)
      (Icc_subset_Icc_right fit m)⟩) hs ht
  have g := PinMoment.peak_first e G₁ bm near
  rw [profile.2.1] at g
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (g.trans
    (mul_le_mul_of_nonneg_left profile.2.2.2.2.1 (by positivity [U.hc]))) (by norm_num)))

end
end CoulombR3.Section3.Anchor

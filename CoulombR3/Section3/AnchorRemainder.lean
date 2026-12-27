import CoulombR3.Section3.AnchorApprox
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

include ok num in
lemma ready (hn : 3 ≤ n) : Restoration.Ready r B A mu₁ P := by
  have v : 2*r.γ+mu₁/2 ≤ mu₁ := by linarith [num.gam,num.funds.2.2,mu₁_pos]
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨fun i t m => (ok.rem i t m).trans (Real.rpow_le_rpow_of_exponent_le p ?_),ok.card,
    fun i j e h t m => (ok.trace mu₁ i j e h t m).trans (Real.rpow_le_rpow_of_exponent_le p ?_)⟩
  · linarith [mu₁_pos]
  linarith

def recorded (P : GroupSystem n) (i j : Fin n) (t : ℝ) : Pair := (history P t i,history P t j)

lemma pair_integral {g : ℝ → PhasePoint} (h : IntervalIntegrable g volume s t) :
    (∫ u in s..t, g u) = ((∫ u in s..t, (g u).1), ∫ u in s..t, (g u).2) := by
  apply Prod.ext
  · exact ((ContinuousLinearMap.fst ℝ R3 R3).intervalIntegral_comp_comm h).symm
  exact ((ContinuousLinearMap.snd ℝ R3 R3).intervalIntegral_comp_comm h).symm

def IsSmall (P : GroupSystem n) (B : ExtendedBackground) (A : ℝ) (i j : Fin n) :=
  ∀ k, i ≠ k → j ≠ k → bulkWeight P B.T A i k ≤ (n:ℝ)^mu₁

def due (r : Coordinates.Range) (n : ℕ) := 2*restFee r mu₁ n 1
include pr ok num in
lemma rem (hn : 3 ≤ n) (ne : i₀ ≠ j₀) (l : IsSmall P B A i₀ j₀)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    ‖P.v i₀ t - P.v i₀ s - ∫ u in s..t, (fieldAt B P i₀ u + single P i₀ j₀ u)‖ ≤ due r n := by
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have b : r.β ≤ mu₁ := by linarith [r.hβγ,num.gam,num.funds.2.2,mu₁_pos]
  have o : untouched r B A mu₁ P i₀ {j₀} :=
    fun k h a => l _ h (fun u => a (Finset.mem_singleton.mpr u.symm))
  have h := individual pr (ready ok num hn) (by simpa using ne : i₀ ∉ ({j₀}: Finset (Fin n))) o b p hs ht
  have e := physical pr.first
  have q := uIcc_subset_Icc hs ht
  rw [intervalIntegral.integral_add (((fc e (prefix_info pr.first).2.2.2 i₀).mono q).intervalIntegrable)
    (((one_cont e i₀ j₀).mono q).intervalIntegrable), ←sub_sub]
  simpa only [due,Finset.sum_singleton,Finset.card_singleton,Nat.cast_one] using h

end
end CoulombR3.Section3.Anchor

import CoulombR3.Section3.SpeedOffer
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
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
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {I₀ Y : Full n} {k₀ : ℕ} {E₁ E₂ : Finset (Sym2 V)}
    {e f e₀ : Sym2 (Fin n)} {Λ : Sym2 (Fin n) → ℝ}
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ (a.J.map H.hom))

variable (run : Specification.Ready r B U bM ε d Z D₀ A b₀ η θ k b n K)

variable {F : Plan r n i}
lemma enroll (g : Grown r B A b₀ η k (labels hn hc) I₀ Y) (idx : Fin i)
    (apply₀ : ∀ {H : Full n} (a : Route r H), a.J.map H.hom = Y → a.cut = none →
      a.Compatible B U A ε D₀ Z b₀ k hn hc →
      (F a idx).Costs B U A θ ∧ (F a idx).Captures B U bM d Z A k b hn hc 1) :
    (file F B U A θ).Admits B U bM d ε D₀ Z A b₀ η k b hn hc := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => Y,fun _ _ => some (),by simp,?_⟩
  rintro ⟨⟩
  refine ⟨⟨I₀,g⟩,fun H le => ⟨idx,rfl,?_⟩⟩
  intro _
  obtain ⟨x,h⟩ := g.done.2.2.2.1.nonempty
  let ξ : (Y.comap H.hom).verts := ⟨⟨x,le.1 h⟩,h⟩
  refine ⟨ξ,none,fun _ h => by contradiction,?_⟩
  intro a e vc
  have m : a.J.map H.hom = Y := by rw [(Mode.specified.inj e).1,within le]
  have u : a.cut = none := by
    have l : (fun v : Mode H => Given H v) a.mode = Given H (.specified (Y.comap H.hom) ξ none) :=
      congrArg (fun v => Given H v) e
    simpa [Route.mode,Given] using l
  obtain ⟨c,z⟩ := apply₀ a m u vc
  change (safe (F a idx) B U A θ).Captures _ _ _ _ _ _ _ _ _ _ _
  rw [safe,ite_eq_left c]
  exact z

lemma file_covers (F : Plan r n i)
    {X : ∀ {n : ℕ} {P : GroupSystem n}, 3 ≤ n → P.cls = (fun _ => 0) → Prop}
    (many : (i:ℝ) ≤ (n:ℝ)^θ)
    (use : ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0},
      Prepared r B A D₀ Z M₀ hn hc → X hn hc →
      (file F B U A θ).Admits B U bM d ε D₀ Z A b₀ η k b hn hc) :
    Covered r B U bM d ε D₀ Z A b₀ η θ k b M₀ X 1 n :=
  ⟨_,file F B U A θ,fun _ => by simpa using many,file_cost F,use⟩

lemma amount {v : ℝ} (h : v < θ) (K : ℝ≥0∞) (fk : K ≠ ⊤) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * ENNReal.ofReal (Real.log n)^l * power n v ≤ power n θ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (PinMoment.log_budget (sub_pos.mpr h) (show 0 ≤ K.toReal from ENNReal.toReal_nonneg) l),eventually_ge_atTop 3]
    with n f b
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have t := log_pos_of_three_le (by exact_mod_cast b : (3:ℝ) ≤ n)
  rw [Real.rpow_zero,mul_one] at f
  conv_lhs => lhs; lhs; rw [← ENNReal.ofReal_toReal fk]
  rw [← ENNReal.ofReal_pow t.le,← ENNReal.ofReal_mul ENNReal.toReal_nonneg, FirstEquality.power,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right f (power_nn n v)).trans ?_)
  rw [← Real.rpow_add pn,sub_add_cancel]

end
end CoulombR3.Section3.VelocityTest

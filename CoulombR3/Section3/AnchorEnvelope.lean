import CoulombR3.Section3.AnchorTruth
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

lemma response_bounds
    (a₁ : Approx B N S 0 Z₁) (a₂ : Approx B N S Y₀ Z₂)
    (p : 0 < N) (hs : s ∈ Icc 0 S) (c : 0 ≤ C) (b : 0 ≤ Y₀)
    (initial : ‖pos (Z₁ s) - pos (Z₂ s)‖ ≤ O)
    (mom : ∀ t ∈ Icc 0 S, (∫ u in uIcc s t, |u-τ| * strength B N (Z₂ u)) ≤ C)
    (budget :
      (pos (Z₁ s) = pos (Z₂ s) ∧ τ = s ∧
        Coordinates.gain C * (‖speed (Z₁ s)-speed (Z₂ s)‖+Y₀) ≤ W) ∨
      (0 ≤ M ∧ (∀ t ∈ Icc 0 S, (∫ u in uIcc s t, strength B N (Z₂ u)) ≤ M) ∧
        multiplier C * (1+M) * (‖speed (Z₁ s)-speed (Z₂ s)‖+Y₀+O) ≤ W))
    (room : ∀ t ∈ Icc 0 S, 4*(O+W*|t-s|) < ‖sep (Z₂ t)‖) :
    ∀ t ∈ Icc 0 S, ‖pos (Z₁ t)-pos (Z₂ t)‖ ≤ O+W*|t-s| ∧
      ‖speed (Z₁ t)-speed (Z₂ t)‖ ≤ W := by
  have claim (t : ℝ) (ht : t ∈ Icc 0 S)
      (l : ∀ v ∈ uIcc s t, ‖sep (Z₁ v)-sep (Z₂ v)‖ ≤ ‖sep (Z₂ v)‖/2) :
      ‖pos (Z₁ t)-pos (Z₂ t)‖ ≤ O+W*|t-s| ∧ ‖speed (Z₁ t)-speed (Z₂ t)‖ ≤ W := by
    have h := a₁.respond a₂ p hs ht l
    have len := duration (Icc_subset_Icc_right a₁.fit hs) (Icc_subset_Icc_right a₁.fit ht)
    have g := h.response len c b (mom t ht)
    have v (u : ℝ) (m : u ∈ uIcc s t) : ‖speed (Z₁ u)-speed (Z₂ u)‖ ≤ W := by
      rcases budget with ⟨q,r,d⟩|⟨_,q,d⟩
      · exact (g.1 (sub_eq_zero.mpr q) r _ m).trans d
      have mp : 0 ≤ multiplier C := by unfold Restoration.multiplier;positivity
      have nn : 0 ≤ 1+∫ u in uIcc s t, strength B N (Z₂ u) :=
        add_nonneg zero_le_one (setIntegral_nonneg measurableSet_uIcc fun _ _ => by
          unfold strength;positivity [B.hL0])
      refine (g.2 _ m).trans (le_trans ?_ d)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl (q _ ht)) mp)
        (add_le_add le_rfl initial) (by positivity) (mul_nonneg mp
          (nn.trans (add_le_add le_rfl (q _ ht))))
    refine ⟨?_,v _ right_mem_uIcc⟩
    rw [add_comm O]
    exact (norm_le_norm_sub_add ..).trans (add_le_add (h.drift v) initial)
  have u := a₁.c.fst.fst.sub a₁.c.snd.fst
  have v := a₂.c.fst.fst.sub a₂.c.snd.fst
  have cont : ContinuousOn (fun t => ‖sep (Z₁ t)-sep (Z₂ t)‖ - ‖sep (Z₂ t)‖/2) (Icc 0 S) :=
    (u.sub v).norm.sub (v.norm.div_const _)
  have b₀ := room s hs
  rw [sub_self,abs_zero,mul_zero,add_zero] at b₀
  have start : ‖sep (Z₁ s)-sep (Z₂ s)‖ - ‖sep (Z₂ s)‖/2 < 0 :=
    by linarith [sep_dist (Z₁ s) (Z₂ s)]
  have h := bootstrap hs cont start (fun t ht h => by
    have k := (claim t ht (fun w g => sub_nonpos.mp (h w g))).1
    linarith [room _ ht,sep_dist (Z₁ t) (Z₂ t)])
  exact fun t ht => claim _ ht (fun u m => (sub_neg.mp (h u (uIcc_subset_Icc hs ht m))).le)

end
end CoulombR3.Section3.Anchor

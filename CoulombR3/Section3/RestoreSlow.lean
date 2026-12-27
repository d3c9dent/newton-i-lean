import CoulombR3.Section3.RestoreResponse
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

variable {i₀ j₀ l : Fin n} {s t₀ u : ℝ}

def fieldAt (B : ExtendedBackground) (P : GroupSystem n) (i : Fin n) (u : ℝ) :=
  B.E u (P.x i u)

def PairODE (B : ExtendedBackground) (P : GroupSystem n) (i j : Fin n) (J : Set ℝ)
    (g : ℝ → R3) :=
  ∀ s ∈ J, ∀ t ∈ J, P.vRel i j t - P.vRel i j s =
    (2:ℝ) • (∫ u in s..t, single P i j u) +
      ((∫ u in s..t, fieldAt B P i u) - ∫ u in s..t, fieldAt B P j u) + (g t - g s)

lemma fc (h : Physical P) (f : P.t₁ ≤ B.T) (i : Fin n) :
    ContinuousOn (fieldAt B P i) (Icc 0 P.t₁) :=
  B.hE_cont.comp (continuousOn_id.prodMk (one_x h i))
    (fun _ h => ⟨⟨h.1,h.2.trans f⟩,trivial⟩)

lemma ode_delta (T : Twin P Q) (b : P.t₁ ≤ B.T) (b' : Q.t₁ ≤ B.T)
    {J : Set ℝ} {g g' : ℝ → R3} (p : PairODE B P i₀ j₀ J g) (q : PairODE B Q i₀ j₀ J g')
    (sub : J ⊆ common P Q) (hs : s ∈ J) (ht : t₀ ∈ J) :
    excess B P Q i₀ j₀ s t₀ = (g t₀ - g' t₀) - (g s - g' s) := by
  have arc := uIcc_subset_Icc (sub hs) (sub ht)
  have x := arc.trans PinMoment.left
  have y := arc.trans PinMoment.right
  have e (i : Fin n) : (∫ u in s..t₀, bg B P Q i u) =
      (∫ u in s..t₀, fieldAt B P i u) - ∫ u in s..t₀, fieldAt B Q i u :=
    intervalIntegral.integral_sub ((fc T.l b i).mono x).intervalIntegrable
      ((fc T.r b' i).mono y).intervalIntegrable
  have d : (∫ u in s..t₀, kick P Q i₀ j₀ u) =
      (∫ u in s..t₀, single P i₀ j₀ u) - ∫ u in s..t₀, single Q i₀ j₀ u :=
    intervalIntegral.integral_sub ((one_cont T.l i₀ j₀).mono x).intervalIntegrable
      ((one_cont T.r i₀ j₀).mono y).intervalIntegrable
  have l := p s hs t₀ ht
  have r := q s hs t₀ ht
  unfold GroupSystem.vRel at l r
  unfold excess resid dv
  rw [e,e,d,smul_sub]
  linear_combination (norm:=abel) l - r

/-- §3.7, l:slowtransfer. The integral form also covers any subinterval
where the two absolutely continuous perturbations satisfy the relative ODE. -/
theorem lemma_3_7_slowtransfer (cur : Curvature B) (p : LocalTestParams)
    {β γ C A c : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hC : 0 < C) (hc : 0 < c) (ha : 0 < A) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {P Q : GroupSystem n} (T : Twin P Q),
      Prefix B p β γ C A c P → Prefix B p β γ C A c Q →
      ∀ {i j : Fin n}, Slow T s(i,j) p.nu →
      ∀ {J : Set ℝ}, OrdConnected J → J ⊆ common P Q →
      ∀ {g g' : ℝ → R3}, PairODE B P i j J g → PairODE B Q i j J g' →
      ∀ {Y M : ℝ}, (∀ u ∈ J, ‖dx P Q j u‖ ≤ Y) → (∀ u ∈ J, ‖g u - g' u‖ ≤ M) →
      ∀ s ∈ J, ∀ t ∈ J, distE P Q i j t ≤ L * amp p.nu n *
        (distE P Q i j s + M + scale p.nu n * Y) := by
  obtain ⟨K,hk,h⟩ := controls B p hβ hβγ hγ hC hc ha
  have k := zero_le_one.trans hk
  have d := coeffSlow_pos B k
  refine ⟨2*coeffSlow B K,by positivity,?_⟩
  filter_upwards [h] with n law P Q T l r i j e J con sub g g' lg rg Y M y m s hs t ht
  have py := (norm_nonneg _).trans (y s hs)
  have pm := (norm_nonneg _).trans (m s hs)
  have b := (prefix_info l).2.2.2
  have b' := (prefix_info r).2.2.2
  have inc : uIcc s t ⊆ J := con.uIcc_subset hs ht
  have ne : i ≠ j := by simpa using e.ne
  refine (response cur ((min_le_left ..).trans b) k p.hnu_pos ne (law T l r _ e)
    (sub hs) (sub ht) py (show 0 ≤ 2*M by positivity) (fun _ hu => y _ (inc hu)) ?_).trans ?_
  rotate_left
  · rw [mul_assoc 2, mul_assoc 2, mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by unfold amp; positivity)
    have a : 0 ≤ distE P Q i j s := by unfold distE; positivity
    have f : 0 ≤ scale p.nu n := by unfold scale; positivity
    linarith [mul_nonneg f py]
  intro u hu
  rw [ode_delta T b b' lg rg sub hs (inc hu),two_mul]
  exact (norm_sub_le ..).trans (add_le_add (m u (inc hu)) (m s hs))

end
end CoulombR3.Section3.Restoration

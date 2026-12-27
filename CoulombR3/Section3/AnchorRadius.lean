import CoulombR3.Section3.AnchorWeights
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

def slowLow (r : Coordinates.Range) (N : ℝ) := N^(-(1/3:ℝ)-2*r.p.nu)
def priceSlow (B : ExtendedBackground) (U : Pins.Calibration) :=
  B.L0 + 36*((U.c^3)⁻¹*U.Θ^2)

include profile in
lemma min_scale (p : 1 ≤ P.N) : P.N^(-(1/3:ℝ)) ≤ G₁.Q := by
  rw [profile.1]
  exact Start.floor_scale p (G₁.hsep 0 ⟨le_rfl,G₁.htau.1.trans G₁.htau.2⟩) (norm_nonneg _)

include profile in
lemma pot_bound (ht : t ∈ Icc 0 P.t₁) :
    P.N⁻¹ * ‖sep (recorded P e.left e.right t)‖⁻¹ ≤ U.Θ := by
  have u := profile.2.2.2.2.2.2 _ ht
  have p := G₁.p_pos
  have v := G₁.hQ
  have h := P.hN
  refine le_trans ?_ profile.2.2.2.2.1
  change P.N⁻¹*(P.r e.left e.right t)⁻¹ ≤ 1 / _
  rw [← mul_inv,one_div]
  exact inv_anti₀ (by positivity) ((mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ v.le G₁.hQ1)).trans (mul_le_mul_of_nonneg_left u h.le))

include profile in
lemma radius_slow (slow : G₁.Q ≤ slowScale P.N r.p.nu) (ht : t ∈ Icc 0 P.t₁) :
    slowLow r P.N ≤ U.Θ * ‖sep (recorded P e.left e.right t)‖ := by
  have p := G₁.p_pos
  have v := G₁.hQ
  have h := P.hN
  have f := profile.2.2.2.2.1
  rw [pulseTheta,div_le_iff₀ (by positivity)] at f
  have q : 1 ≤ U.Θ * (P.N*G₁.p*slowScale P.N r.p.nu ^ 2) :=
    f.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ v.le slow 2) (by positivity)) U.ht.le)
  have eq : slowLow r P.N * P.N * slowScale P.N r.p.nu ^ 2 = 1 := by
    unfold slowLow slowScale
    rw [← Real.rpow_mul_natCast h.le,←Real.rpow_add_one h.ne',← Real.rpow_add h]
    push_cast
    rw [show -(1/3:ℝ)-2*r.p.nu+1+(-(1/3)+r.p.nu)*2 = 0 by ring,Real.rpow_zero]
  have nn : 0 ≤ slowLow r P.N := Real.rpow_nonneg h.le _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (profile.2.2.2.2.2.2 _ ht) U.ht.le)
  calc
    slowLow r P.N ≤ slowLow r P.N * (U.Θ * (P.N*G₁.p*slowScale P.N r.p.nu ^ 2)) :=
      le_mul_of_one_le_right nn q
    _ = (slowLow r P.N * P.N * slowScale P.N r.p.nu ^ 2) * (U.Θ * G₁.p) := by ring
    _ = _ := by rw [eq,one_mul]

include profile in
lemma mass_slow (slow : G₁.Q ≤ slowScale P.N r.p.nu) :
    PinMoment.amount e (Icc 0 P.t₁) ≤ (U.c^3)⁻¹*U.Θ^2*P.N^(3*r.p.nu) := by
  have h := P.hN
  have p := G₁.p_pos
  have v := G₁.hQ
  have m : PinMoment.amount e (Icc 0 P.t₁) ≤ (G₁.c^3)⁻¹ * G₁.Dscale := by
    simpa [PinMoment.amount,cubic,Repeat.radius] using G₁.cubic_tail (M:=0) le_rfl
  have q : G₁.Dscale = pulseTheta P.N G₁.p G₁.Q ^ 2 * (P.N*G₁.Q^3) := by
    unfold PulseProfile.Dscale pulseTheta
    field_simp
  rw [q,profile.2.1] at m
  rw [mul_assoc ((U.c^3)⁻¹)]
  refine m.trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by unfold pulseTheta;positivity) profile.2.2.2.2.1 2)
    ?_ (by positivity) (sq_nonneg _)) (by positivity [U.hc]))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.le slow 3) h.le).trans_eq ?_
  unfold slowScale
  rw [←Real.rpow_mul_natCast h.le, mul_comm,←Real.rpow_add_one h.ne']
  push_cast
  congr 1;ring

end
end CoulombR3.Section3.Anchor

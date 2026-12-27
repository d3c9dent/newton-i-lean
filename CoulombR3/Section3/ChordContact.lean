import CoulombR3.Section3.ChordScales
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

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


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable {H₁ Q : ℝ} (f₁ : Rates B W C H₁ n) {i j : Fin n}

def Contact (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n : ℕ) :=
  ∀ P : GroupSystem n, r.Prefixes B A P → ∀ i j, i ≠ j → Seen B A P i j →
    ∃ t ∈ Icc 0 P.t₁, P.r i j t * P.qScale i j t ≤ fanInner n

lemma contact (r : Coordinates.Range) (B : ExtendedBackground) (ap : 0 < A) :
    ∀ᶠ n in atTop, Contact r B A n := by
  obtain ⟨_,_,_,_,N,h⟩ := proposition_bulk_proof B.toVlasovBackground r.β r.γ
    r.hβ r.hβγ r.hγ r.C r.hC A ap r.c r.hc
  obtain ⟨K,_,f⟩ := fan_physical_present_hit.{0} B.toVlasovBackground A ap (bulkKStar r.β)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop K] with n h₁ h₂ P p i j ne big
  obtain ⟨Ω,inst,S,x,u,g,a,b,c,d,e,_⟩ := p.first
  obtain ⟨t,v,l⟩ := f h₂ g (h n h₁ S x u P g a b c d e).2.1 _ _ ne big
  exact ⟨t,by rwa [g.2.2.2.1],l⟩

include f₁ in
lemma touched (eq : P.r i j t * P.qScale i j t ≤ fanInner n)
    (a : ‖z - history P t i‖ ≤ secondary n) (b : ‖z' - history P t j‖ ≤ secondary n) :
    Hit n z z' := by
  obtain ⟨u,v,w,_,_,_,p⟩ := small_scale f₁.pn
  have l : ‖z.1-z'.1‖ ≤ secondary n + P.r i j t + secondary n :=
    move_cost ((norm_fst_le _).trans a) ((norm_fst_le _).trans ((norm_sub_rev ..).le.trans b))
  constructor
  · have s : fanInner n ≤ here n ^ 2 := by
      unfold fanInner here
      rw [←Real.rpow_mul_natCast (zero_le_one.trans f₁.pn)]
      exact Real.rpow_le_rpow_of_exponent_le f₁.pn (by norm_num [gamma0])
    have g : P.r i j t ≤ broad n := small_dist P i j t f₁.pn (eq.trans s)
    linarith only [g,l,f₁.sec,u,v,w]
  intro m
  have k : ‖z.2-z'.2‖ ≤ secondary n + ‖P.vRel i j t‖ + secondary n :=
    move_cost ((norm_snd_le _).trans a) ((norm_snd_le _).trans ((norm_sub_rev ..).le.trans b))
  have g := bound_q p (show floorV n/4 ≤ ‖P.vRel i j t‖ by
    linarith only [m,k,f₁.sec,f₁.high.2.2,f₁.fast_enough,u])
  have y := bound_dist f₁.high.1 g (by linarith only [f₁.chord,eq])
  linarith only [l,y,f₁.sec,u]

lemma scale_tight (p : 1 ≤ N) (d₁ : d ≤ 1/100) (u : N^(-alpha0) ≤ A) :
    Pins.scaleBudget N d A ≤ N^(-1/2+1/100+alpha0/2) := by
  have np := zero_lt_one.trans_le p
  unfold Pins.scaleBudget
  refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (Real.rpow_pos_of_pos np _) u (show (-1/2:ℝ) ≤ 0 by norm_num))
    (by positivity : 0 ≤ N^(-1/2+d))) ?_
  rw [←Real.rpow_mul np.le,←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le p (by linarith)
end Pivot

end
end CoulombR3.Section3.OneChord

import CoulombR3.Section3.CoarseGlobal
import CoulombR3.Section2.FanPhysical
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

def Seen (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n) (l r : Fin n) :=
  (n:ℝ)^(-alpha0) ≤ bulkWeight P B.T A l r

def here (N : ℝ) := N^(-(1/5:ℝ))
lemma under {N : ℝ} (a : 1 ≤ N) : here N ≤ allowance N :=
  Real.rpow_le_rpow_of_exponent_le a (by norm_num)

lemma small_dist (P : GroupSystem n) (i j : Fin n) (s : ℝ) {N : ℝ} (n₁ : 1 ≤ N)
    (d : P.r i j s * P.qScale i j s ≤ here N ^ 2) :
    P.r i j s ≤ here N := by
  have r : 0 ≤ P.r i j s := norm_nonneg _
  have l : 0 ≤ here N := Real.rpow_nonneg (by linarith) _
  have u : here N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n₁ (by norm_num)
  unfold GroupSystem.qScale at d
  rcases min_choice (1:ℝ) (P.r i j s+‖P.vRel i j s‖+(Real.sqrt (P.N*P.r i j s))⁻¹) with e|e
  · rw [e,mul_one] at d
    exact d.trans (by nlinarith)
  rw [e] at d
  have non : 0 ≤ (Real.sqrt (P.N*P.r i j s))⁻¹ := by positivity
  nlinarith [mul_nonneg r (norm_nonneg (P.vRel i j s)),mul_nonneg r non]

def Reaches (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n : ℕ) :=
  ∀ P : GroupSystem n, w.Prefixes B A P → ∀ i j, i ≠ j → Seen B A P i j →
    ∃ t ∈ Icc 0 P.t₁, P.r i j t ≤ here n

theorem reaches (w : Coordinates.Range) (B : ExtendedBackground) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Reaches w B A n := by
  obtain ⟨_,_,_,_,N,h⟩ := proposition_bulk_proof B.toVlasovBackground w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A ap w.c w.hc
  obtain ⟨K,_,f⟩ := fan_physical_present_hit.{0} B.toVlasovBackground A ap (bulkKStar w.β)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop K,eventually_ge_atTop 1] with n h₁ h₂ h₃
  intro P p i j ne big
  obtain ⟨Ω,inst,S,x,u,g,a,b,c,d,e,_⟩ := p.first
  obtain ⟨t,v,l⟩ := f h₂ g (h n h₁ S x u P g a b c d e).2.1 _ _ ne big
  have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast h₃
  refine ⟨t,by rwa [g.2.2.2.1],small_dist P i j t n₁ (l.trans ?_)⟩
  unfold here fanInner
  rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num [gamma0])

end
end CoulombR3.Section3.TreeVolume

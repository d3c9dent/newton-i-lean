import CoulombR3.Section3.ChordMomentum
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
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

def sizeFactor (W : ℝ) := 6+2*W

structure Rates (B : ExtendedBackground) (W C H : ℝ) (N : ℝ) : Prop where
  pn : 1 ≤ N
  w : 0 ≤ W
  c : 0 ≤ C
  h : 0 ≤ H
  primary : 4*Anchor.primary N ≤ thin N
  sec : 8*secondary N ≤ thin N
  fast : (B.L0+B.Emax+H*(C*sizeFactor W)+2)*gap N ≤ floorV N/2
  long : C*sizeFactor W*delay N < N^(-(1/3:ℝ))*gap N
  chord : 8*fanInner N ≤ thin N*floorV N
  point : 8*N^(-1/2+1/100+alpha0/2) ≤ thin N*floorV N

lemma rates (B : ExtendedBackground) (wp : 0 ≤ W) (cp : 0 ≤ C) {H : ℝ} (hp : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop, Rates B W C H n := by
  filter_upwards [eventually_ge_atTop 1,
    pay (show -(1/2:ℝ)+2*mu₁ < -(48/100:ℝ) by norm_num [mu₁]) 4,
    pay (show -(1/2:ℝ)+4*mu₁ < -(48/100:ℝ) by norm_num [mu₁]) 8,
    pay (show -(1/100:ℝ) < -(1/1000) by norm_num) (2*(B.L0+B.Emax+H*(C*sizeFactor W)+2)),
    pay (show -(36/100:ℝ) < -(1/3) + -(1/100) by norm_num) (C*sizeFactor W),
    pay (show -(1/2:ℝ) + 2*gamma0 < -(48/100)+ -(1/1000) by norm_num [gamma0]) 8,
    pay (show (-1/2:ℝ)+1/100+alpha0/2 < -(48/100)+ -(1/1000)
      by norm_num [alpha0,beta0,gamma0]) 8] with n n₀ pr sec fast long chord point
  have pn : 0 < (n:ℝ) := by exact_mod_cast n₀
  rw [Real.rpow_add pn] at long
  rw [Real.rpow_add pn (-(48/100:ℝ))] at chord point
  exact ⟨by exact_mod_cast n₀,wp,cp,hp,pr.le,sec.le,by unfold gap floorV;linarith only [fast],
    long,chord.le,point.le⟩

variable {H₁ : ℝ}

lemma small_scale (p : 1 ≤ N) :
    0 < thin N ∧ thin N ≤ delay N ∧ delay N ≤ broad N ∧ broad N ≤ gap N ^ 2 ∧
    gap N ^ 2 ≤ gap N ∧ gap N ≤ floorV N ∧ floorV N ≤ 1 := by
  have q := zero_lt_one.trans_le p
  rw [gap_sq q]
  unfold gap thin delay broad floorV
  refine ⟨by positivity,?_,?_,?_,?_,?_,Real.rpow_le_one_of_one_le_of_nonpos p (by norm_num)⟩ <;>
    exact Real.rpow_le_rpow_of_exponent_le p (by norm_num)

lemma Rates.sec_le (f : Rates B W C H₁ N) : secondary N ≤ thin N := by
  linarith [f.sec,(small_scale f.pn).1]

lemma Rates.fast_enough (f : Rates B W C H₁ N) : 4*gap N ≤ floorV N := by
  obtain ⟨a,b,c,d,e,_⟩ := small_scale f.pn
  have p := a.trans_le (b.trans (c.trans (d.trans e)))
  have u : 0 ≤ B.L0+B.Emax+H₁*(C*sizeFactor W) := by
    unfold sizeFactor;positivity [B.hL0,B.hEmax,f.h,f.c,f.w]
  nlinarith only [f.fast,mul_nonneg u p.le]

lemma Rates.high (f : Rates B W C H₁ N) :
    0 < floorV N ∧ 0 < gap N ∧ thin N ≤ gap N := by
  obtain ⟨a,b,c,d,e,g,_⟩ := small_scale f.pn
  have h := b.trans (c.trans (d.trans e))
  exact ⟨a.trans_le (h.trans g),a.trans_le h,h⟩
end Pivot

end
end CoulombR3.Section3.OneChord

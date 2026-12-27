import CoulombR3.Section3.WindowMoment
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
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
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

lemma angle_small (pref : r.Prefixes B A P) (p : LocalTestParams)
    (pn : 1 < (n:ℝ)) (ht : Height r B U A mu₁ n)
    (w : Section3.weight B A f ≤ (n:ℝ)^p.lamStar) :
    U.angle B f ≤ (n:ℝ)^(-(1/10):ℝ) := by
  have pl := zero_lt_one.trans pn
  by_contra! high
  have a : (n:ℝ)^(-mu₁)*((n:ℝ)*((n:ℝ)^(-(1/3):ℝ))^2*((n:ℝ)^(-(1/10):ℝ))^2) ≤ (n:ℝ)^p.lamStar :=
    le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (locate_scale pn.le pref f).1 2) pl.le) (pow_le_pow_left₀ (by positivity) high.le 2)
        (by positivity) (by positivity)) (by positivity)) ((ht P pref f).trans w)
  rw [←Real.rpow_mul_natCast pl.le,←Real.rpow_mul_natCast pl.le,
    show ∀ b : ℝ, (n:ℝ)*(n:ℝ)^b = (n:ℝ)^(1+b) by
      intro b;rw [Real.rpow_add pl,Real.rpow_one],
    ←Real.rpow_add pl,←Real.rpow_add pl] at a
  have c := p.hlamStar_lt
  exact (Real.rpow_lt_rpow_of_exponent_lt pn (by norm_num [mu₁] at *;linarith)).not_ge a

structure Tails (p : LocalTestParams) (U : Pins.Calibration) (A : ℝ) (n : ℕ) : Prop where
  logs : logOK p A n
  tiny : 2*(n:ℝ)^(-(3/100):ℝ) < band n p
  near : (U.c^3)⁻¹*(1+(n:ℝ)^p.nu)*(n:ℝ)^(-(1/10):ℝ) ≤
    band n p*(band n p*(n:ℝ)^(-p.a))
  far : A*Real.log (n:ℝ)*(n:ℝ)^(-(1/1000):ℝ) ≤ band n p*(n:ℝ)^(-p.a)

lemma tails (p : LocalTestParams) (U : Pins.Calibration) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Tails p U A n := by
  have hp := p.hlam_lt
  norm_num at hp
  have a : -(3/100:ℝ) < -p.nu := by linarith [p.hnu_lt]
  have h : p.nu+ -(1/10) < -p.nu+(-p.nu+ -p.a) := by rw [p.a_eq];linarith [p.hnu_lt]
  filter_upwards [logs p ap,Anchor.pay a 2,Anchor.pay h (2*(U.c^3)⁻¹),
    eventually_ge_atTop 1] with n lg v w u
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast u
  have pl := zero_lt_one.trans_le pn
  refine ⟨lg,v,?_,?_⟩
  · rw [Real.rpow_add pl,Real.rpow_add pl,Real.rpow_add pl] at w
    have q := Real.one_le_rpow pn p.hnu_pos.le
    unfold band
    apply le_trans _ w.le
    have hc := U.hc
    nlinarith only [mul_le_mul_of_nonneg_left q
      (show 0 ≤ (U.c^3)⁻¹*(n:ℝ)^(-(1/10):ℝ) by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right lg (by positivity)) ?_
  unfold band
  rw [←Real.rpow_add pl,←Real.rpow_add pl]
  apply Real.rpow_le_rpow_of_exponent_le pn
  rw [p.a_eq]
  linarith [p.hnu_lt]

include tr in
lemma largeD (ok' : logOK p A n) (z : P.N^(-p.a/2) < (f.dStar B.Tbar).real univ) :
    (n:ℝ)^(-p.a) ≤ Section3.weight B A f := by
  have h := z.trans_le (D_total tr _ _)
  rw [tr.size] at h
  have a : 0 ≤ Section3.weight B A f := by rw [←tr.bill];exact measureReal_nonneg
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le tr.old) (p.a/2))
  rw [←Real.rpow_add (zero_lt_one.trans_le tr.old),show p.a/2+ -p.a = -p.a/2 by ring]
  exact h.le.trans (mul_le_mul_of_nonneg_right ok' a)

end
end CoulombR3.Section3.WindowTest

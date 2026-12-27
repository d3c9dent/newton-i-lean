import CoulombR3.Section3.NearSurge
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.NearAngle
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord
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

def Height (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A ζ : ℝ) (n : ℕ) :=
  ∀ P : GroupSystem n, r.Prefixes B A P → ∀ e : LocalEdge P,
    (n:ℝ)^(-ζ)*((n:ℝ)*e.initialScale^2 * (U.angle B e)^2) ≤ Section3.weight B A e

lemma height (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (ap : 0 < A) (p : 0 < ζ) : ∀ᶠ n : ℕ in atTop, Height r B U A ζ n := by
  let qf := U.Cq * (1+Real.log U.Cq)^2
  let K := min ((4*U.C^2*U.Cq^2)⁻¹) ((8*U.C^3*qf)⁻¹)
  have e := zero_lt_one.trans_le U.hq
  have hK : 0 < K := by
    have g : 0 < qf := by unfold qf;positivity [Real.log_nonneg U.hq]
    unfold K;exact lt_min (by positivity [U.hC]) (by positivity [U.hC])
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_log_lt_power p (show 0 < A/K by positivity)))]
    with n hn hm P pr a
  have size := (physical pr.first).size
  have hN : 3 ≤ P.N := by rw [size];exact_mod_cast hn
  obtain ⟨_,_,_,_,_,sys,_⟩ := pr.first
  have ht := sys.2.2.2.1.trans_le sys.2.1
  rw [←omega_weight pr.first hN ap,←size]
  cases h : U.peak B a with
  | none =>
    simp [Pins.Calibration.angle,Pins.Calibration.radiusAt,h,pulseTheta,measureReal_nonneg]
  | some F =>
    obtain ⟨u,_,c,d,_⟩ := U.peak_fits h
    have g : F.qFactor = qf := by unfold PulseProfile.qFactor qf; rw [d]
    have z := F.totalWeight_lower B.hT ap hN ht
    rw [c,d,g,←mul_assoc] at z
    have hL : 0 < Real.log P.N := Real.log_pos (by linarith)
    have b : P.N^(-ζ) ≤ (A*Real.log P.N)⁻¹ * K := by
      rw [←size,div_mul_eq_mul_div,div_lt_iff₀ hK] at hm
      rw [Real.rpow_neg P.hN.le,←div_eq_inv_mul,inv_eq_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos P.hN _) (mul_pos ap hL)]
      simpa only [one_mul,mul_comm] using hm.le
    have t : P.N*F.Q^2*pulseTheta P.N F.p F.Q^2 = F.Wscale := by
      have := P.hN
      have := F.hQ
      have := F.p_pos
      unfold pulseTheta PulseProfile.Wscale pulseAmp;field_simp
    simp only [Pins.Calibration.angle,Pins.Calibration.radiusAt,h,Option.elim_some,←u,t]
    rw [show (a.omega B.T B.Tbar A).real univ = P.totalWeight a.left a.right B.T A from
      P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT B.hTbar ap hN ht]
    exact (mul_le_mul_of_nonneg_right b F.Wscale_pos.le).trans z

end
end CoulombR3.Section3.NearAngle

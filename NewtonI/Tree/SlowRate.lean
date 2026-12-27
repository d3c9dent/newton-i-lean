import NewtonI.Tree.Bridges

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
variable {e f : Edge A.n} {t : ℝ}
open Weights

variable {F : PriceData} {D : ℝ → ℝ} {a : ℝ} {j₀ : RoughPin}
open PriceData
variable {u₁ : R3} {r₀ : ℝ}
variable {j : RoughPin} {J : Set ℝ} {z₂ : PhasePoint} {k : ℕ}
open MeasureTheory
variable {M : ℝ}
open TreeVolume
variable {j₁ : Ed q}

lemma flat_rate {P : Pulse} {E : Weights.Extra P} {τ C : ℝ}
    (U : Weights.Uniform E τ C) (hx : t ∈ Icc (-P.d) P.s) :
    (pulseSignal E.ω).rate t ≤ ENNReal.ofReal (40*C^10*E.w/P.width τ) := by
  have hc := U.pos
  have hw := E.w_pos
  have hd := U.hh
  have ha' := U.AA
  have h : C^2*(5*C^3*P.amp τ) ≤ 40*C^10*E.w := by
    linarith [mul_le_mul_of_nonneg_left U.base_weight (pow_pos hc 5).le]
  apply rate_split _ hx
  · intro _
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hd]
    apply le_trans _ h
    change E.Λ*(P.start/P.Z)/P.d*P.width τ ≤ _
    have he : E.Λ*P.Z⁻¹ ≤ C^2 :=
      (mul_le_mul_of_nonneg_right E.Λ_upper (inv_pos.mpr P.ZZ).le).trans U.factor
    have h' := (div_le_iff₀ P.dd).mpr U.negative_duration
    calc
      _ = (E.Λ*P.Z⁻¹)*(P.width τ/P.d)*P.start := by ring
      _ ≤ C^2*C^2*P.amp τ := mul_le_mul
        (mul_le_mul he h' (div_nonneg hd.le P.dd.le) (sq_nonneg _))
        U.initial_mass P.initial.le (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (U.power 4 5 (by decide)) ha'.le, mul_pos (pow_pos hc 5) ha']
  · intro pos
    apply ENNReal.ofReal_le_ofReal
    have ht : t ∈ P.J := ⟨pos.le,hx.2⟩
    rw [le_div_iff₀ hd]
    apply (mul_le_mul_of_nonneg_right (E.upper ht) hd.le).trans
    change E.R*(P.rate t/P.Z)*P.width τ ≤ _
    calc
      _ = E.R*P.Z⁻¹*(P.rate t*P.width τ) := by ring
      _ ≤ _ := (mul_le_mul U.factor (U.flat_pos ht)
        (mul_nonneg (P.rate_nn ht) hd.le) (sq_nonneg _)).trans h


lemma flat_physical (s : P.Stopped) (i : P.G.isolated P.L e) (ht : t ∈ edgeSupport P e) :
    (actualSignal P e).rate t ≤ ENNReal.ofReal (P.K * P.G.w e / P.G.h e) := by
  have u := P.uniform s i
  exact (flat_rate u ht).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Local.Edges.common_le P.unit_C
      (by decide) (by norm_num)) (P.G.ww e).le) (P.G.hh e).le))

lemma height_bound {N ν k v h : ℝ} (hn : 0 < N)
    (b : 0 < k) (hw : 0 < v) (vk : k ≤ N ^ ν)
    (w : v ≤ N^(1/3+3*ν)) (g : N^(-3*ν)/k ≤ h) :
    k * v / h ≤ N⁻¹ * slowHeight N ν := by
  have v₁ := mul_le_mul vk w hw.le (Real.rpow_nonneg hn.le _)
  have v₂ := (div_le_div_of_nonneg_left (Real.rpow_nonneg hn.le (-3*ν))
    b vk).trans g
  apply (div_le_div₀ (by positivity) v₁ (by positivity) v₂).trans_eq
  rw [slowHeight,←Real.rpow_neg_one,←Real.rpow_add hn,←Real.rpow_sub hn,←Real.rpow_sub hn,
    ←Real.rpow_add hn]
  congr 1
  ring

lemma slow_rate (s : P.Stopped) (h : P.G.fuse P.L e) (ht : t ∈ edgeSupport P e) :
    (actualSignal P e).rate t ≤ ENNReal.ofReal P.N⁻¹ *
      ENNReal.ofReal (slowHeight P.N P.L.nu) := by
  obtain ⟨i,_,w,_,k,_,_⟩ := (P.proposition_local s).fusion _ h
  have a := P.sizes s
  have b : 0 < P.K := zero_lt_one.trans_le a.one
  have hn := P.nn
  apply (flat_physical s i ht).trans
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have vk : P.K ≤ P.N ^ P.L.nu := a.small.trans
    (Real.rpow_le_rpow_of_exponent_le P.one (by unfold LocalTestParams.chi;linarith [P.L.hnu_pos]))
  exact height_bound hn b (P.G.ww e) vk w k

end
end NewtonI.Tree



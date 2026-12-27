import NewtonI.Tree.SlowBox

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

def SlowRoom (bg : Background) (a : ℝ) (n : ℕ) :=
  (bg.T+a)*unitBallVolumeR3^2 ≤ (n:ℝ)^(nu bg/1000) ∧
  unitBallVolumeR3 ≤ (n:ℝ)^(nu bg/1000)

lemma slow_room (bg : Background) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, SlowRoom bg a n := by
  have hp := div_pos (nu_pos bg) (by norm_num : (0:ℝ)<1000)
  have t := (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  exact (t.eventually (eventually_ge_atTop _)).and (t.eventually (eventually_ge_atTop _))

lemma nu_eq (a : PrefixOK P ch C₀) : P.L.nu = nu bg := by
  rw [Trial.L,a.choice]; rfl

lemma nu_short (bg : Background) : nu bg < 1/1000 := by
  have v := lam_small bg
  norm_num at v
  linarith only [v,nu_small bg]

lemma stretch_small (a : PrefixOK P ch C₀) :
    stretch A ≤ (A.n:ℝ)^(nu bg/1000) := by
  have c : stretch A ≤ P.K := by
    rw [stretch_eq P]
    exact Local.Edges.common_le P.unit_C (by decide) (by norm_num)
  rw [←nu_eq a]
  exact c.trans (P.sizes a.stop).small

lemma slow_pow {N ν X y : ℝ} (n : 1 ≤ N) (v : 0 < ν)
    (x : 0 < X) (hx : X ≤ N^(ν/1000)) (hy : y ≤ N^(ν/1000))
    (hk : k ≤ 999) : y * X^k ≤ N^ν := by
  have hn := zero_lt_one.trans_le n
  apply (mul_le_mul hy (pow_le_pow_left₀ x.le hx k) (by positivity) (by positivity)).trans
  rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
  apply Real.rpow_le_rpow_of_exponent_le n
  have h : (k:ℝ) ≤ 999 := by exact_mod_cast hk
  nlinarith

lemma control_tag (g : PrefixOK P ch C₀) (m : Matches bg A A.n) (ha : 0 < a)
    (r : 1 ≤ M) (b : SlowRoom bg a A.n) :
    Control a A.T M (P.N^(-(2/3:ℝ)+15*nu bg)) (P.N^(13*nu bg))
      (volume.withDensity (slowPin a A.T P.N (nu bg) (stretch A))) := by
  have xp : 0 < stretch A := by rw [stretch_eq P]; have := P.pos_C; positivity
  have x := stretch_small g
  have u : stretch A * slowScale P.N (nu bg) ≤ M := by
    apply le_trans _ r
    have hn := P.nn
    unfold slowScale
    apply (mul_le_mul_of_nonneg_right (show stretch A ≤ P.N^(nu bg/1000) from x)
      (by positivity)).trans
    rw [←Real.rpow_add hn]
    exact Real.rpow_le_one_of_one_le_of_nonpos P.one (by linarith [nu_short bg])
  refine ⟨slow_mass P.nn A.D.B.hT ha xp ?_,
    slow_rough P.nn xp (zero_lt_one.trans_le r) ?_ u _ _,
    invariant (slow_meas ..) (slow_turn _ _ _ _ _)⟩
  · rw [slowVol,m.2.1]
    exact slow_pow P.one (nu_pos bg) xp x b.1 (by decide)
  exact slow_pow P.one (nu_pos bg) xp x b.2 (by decide)

end
end NewtonI.Tree


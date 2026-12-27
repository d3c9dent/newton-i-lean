import CoulombR3.Section3.KickSize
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

namespace Kick
variable {e : LocalEdge P} {F : PulseProfile P e.left e.right} {s a N : ℝ} {l : LocalTestParams}

structure Sized (B : ExtendedBackground) (U : Pins.Calibration) (M A N : ℝ) : Prop where
  big : 3 ≤ N
  prices : ∀ p Q : ℝ, let c := coef B U
    p ≤ c*(c*Real.log N/A)*N^(-(7/10:ℝ)) →
    Q⁻¹ ≤ c*Real.sqrt (c*Real.log N/A)*N^(3/20:ℝ) →
    p ≤ N^(-(2/3:ℝ)) ∧ Q⁻¹ ≤ N^(1/6:ℝ)
  lower : 1 < dMin U * N^(1/3:ℝ)
  small : M ≤ N^((1/2:ℝ)-1/3000)

lemma sized (B : ExtendedBackground) (U : Pins.Calibration) (M : ℝ) (ap : 0 < A) :
    ∀ᶠ N : ℝ in atTop, Sized B U M A N := by
  have hq := zero_lt_one.trans_le U.hq
  have hc := U.hC
  have dp : 0 < dMin U := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 3,
    hardpredict_eventually_power_inputs (coef_pos B U) ap,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).eventually (eventually_gt_atTop (1/dMin U)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2-1/3000)).eventually_ge_atTop M] with N b h d m
  exact ⟨b,h,(div_lt_iff₀' dp).mp d,m⟩

lemma sized_profile (v : Sized B U M A P.N) (ap : 0 < A) (u : P.t₁ ≤ B.T)
    (k : U.peak B e = some F) (h : large B A e) :
    1 < (e.dStar B.Tbar).real univ ∧ M*F.h ≤ roughDelta P.N := by
  obtain ⟨a,b⟩ := sizes ap v.big u k h
  obtain ⟨p,q⟩ := v.prices F.p F.Q a b
  have r := P.hN
  have z := F.p_pos
  have y := F.hQ
  constructor
  · obtain ⟨_,_,c,g,_⟩ := U.peak_fits k
    have k := (F.DStar_mass B.hTbar).1
    rw [c,g] at k
    apply lt_of_lt_of_le v.lower
    refine le_trans ?_ k
    have cp := U.hC
    have cq := zero_lt_one.trans_le U.hq
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ dMin U from le_min (by positivity) (by positivity))
    rw [PulseProfile.Dscale]
    apply (le_inv_comm₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ P.N * (P.N^(-(2/3:ℝ)))^2 * 1 := by gcongr; exact F.hQ1
      _ = _ := by
        rw [mul_one,←Real.rpow_mul_natCast r.le,mul_comm,←Real.rpow_add_one r.ne',←Real.rpow_neg r.le]
        push_cast; ring_nf
  rw [PulseProfile.h,div_eq_mul_inv]
  calc
    _ ≤ P.N^(1/2-1/3000:ℝ) * (P.N^(-(2/3:ℝ))*P.N^(1/6:ℝ)) :=
      mul_le_mul v.small (mul_le_mul p q (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [←Real.rpow_add r,←Real.rpow_add r]; unfold roughDelta; ring_nf

lemma centre_time (v : Sized B U M A P.N) (ap : 0 < A) (u : P.t₁ ≤ B.T)
    (k : U.peak B e = some F) (h : large B A e) (m : s ∈ Pins.centralBand B U e M) :
    -roughDelta P.N ≤ s ∧ |s-F.tau| ≤ M*F.h := by
  have l := (sized_profile v ap u k h).2
  have j : |s-F.tau| ≤ M*F.h := by
    simpa only [Pins.centralBand,mem_ofPred_eq,Pins.Calibration.centre,
      Pins.Calibration.width,k,Option.elim_some] using m
  exact ⟨by linarith [(abs_le.mp j).1,F.htau.1],j⟩

end Kick

end
end CoulombR3.Section3.TreeVolume

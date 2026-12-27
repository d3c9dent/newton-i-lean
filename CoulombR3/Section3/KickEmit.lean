import CoulombR3.Section3.KickPrediction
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

def Emit (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M A C : ℝ) (n : ℕ) := ∀ {P : GroupSystem n}, w.Prefixes B A P →
      ∀ {l : LocalTestParams} {d : ℝ}, Lane P B U l A d M →
      ∀ e : LocalEdge P, large B A e → ∀ t ∈ Pins.domain B e,
      t ∈ Pins.centralBand B U e M → Prediction B P C e.left e.right (token P e.left e.right t)

lemma emission (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (mg : 1 ≤ M) (ap : 0 < A) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Emit w B U M A C n := by
  obtain ⟨R,_,hR,_,_,raw⟩ := localPair_profile_bounds B.toVlasovBackground w.β
  have u := U.hC
  have mp : 0 < M := zero_lt_one.trans_le mg
  have h7 : 0 ≤ aim U M := by unfold aim; positivity
  obtain ⟨N₀,predict⟩ := hardpredict_from_weight (R:=U.R)
    B.hT ap (coef_pos B U) U.ht.le U.hc U.hC U.hq B.hL0 h7 hR
  obtain ⟨_,_,_,_,N,bulk⟩ := proposition_bulk_proof B.toVlasovBackground w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A ap w.c w.hc
  filter_upwards [eventually_ge_atTop (budget U M R)] with C cg
  have ok := enough hR cg
  filter_upwards [eventually_ge_atTop N,tendsto_natCast_atTop_atTop.eventually_ge_atTop N₀,
    tendsto_natCast_atTop_atTop.eventually (sized B U M ap)] with n hn n₀ size
  intro P r l d L e H t ht band
  obtain ⟨Ω,inst,S,y₂,s,sys,x,y,b,c,y₁,_⟩ := r.first
  have hs := sys.2.2.2.1
  have fit := hs.le.trans sys.2.1
  rw [←sys.2.2.2.2.1] at size n₀
  have n1 : 1 ≤ P.N := by linarith [size.big]
  obtain ⟨⟨iso,_⟩,F,f⟩ := centred L n1 H
  obtain ⟨_,fc,fg,fq,th,fp,_⟩ := U.peak_fits f
  have a := valid_pin L.table ht
  obtain ⟨gt,h⟩ := centre_time size ap fit f H band
  obtain ⟨p,q⟩ := at_band mg f a h
  have hw := big_price ap size.big fit F H
  have hr := (raw sys (bulk n hn S y₂ s P sys x y b c y₁).2.1 _ _ e.property.2.2).1
  have z := hr _ a
  have wid := token_width ht hR a f z
  obtain ⟨t₁,h₁,h₂⟩ := iso
  let O := physicalIsolatedPair sys e (P.qScale_pos_of_r_pos (F.hsep t₁ h₁)) U.he.le
    (by simpa only [hs] using h₂)
  obtain ⟨K,kt,kn,kx,kv,km,ex,fr,fl⟩ := predict F O n₀ size.big sys.2.1
    (sys.2.1.trans B.hT_le_one) hs.symm rfl rfl fc fg fq fp (le_max_left ..) th hw
    (fun _ _ => rfl) (fun v hv => L.tests.heavy_correction e H v (hs.symm ▸ hv))
    (pin t) (show pin t ∈ Icc 0 s from hs ▸ a) rfl z p
  have launch : Launch P.N B.T (token P e.left e.right t) K := by
    refine ⟨token_domain a fit F,kt,kn,?_,kv⟩
    rw [pre_token]
    exact kx
  rw [kn] at km fr fl
  have sh := F.hq _ a
  rw [fq,←token_speed] at sh
  have ray : Ray P.N B.T U R F.Q (token P e.left e.right t) K :=
    ⟨launch,sh.1,sh.2,wid,km,fr,fl⟩
  exact ⟨ray.allow ok n1 F.hQ gt B.Tbar,
    prediction_error launch (F.htau.1.trans F.htau.2) fit (by rw [hs]; exact ex),
    fun r d => (q _ d).trans (mul_le_mul_of_nonneg_right ok.sep (F.hsep _ d).le)⟩

end Kick

end
end CoulombR3.Section3.TreeVolume

import NewtonI.Pins.NoPair

/-! Projected times on the three types of path edges. In the recent case
it is the weight of the chord, not the path length, which pays for the
displacement of the pin. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace SyncPin
variable {A : Cover.Family} {R S : Trial A} {H : (Complete A.n).Subgraph}
  {C : Finset (Sym2 H.verts)} {e f : Sym2 H.verts} {bg : Background}
  {i j : ℕ} {a t : ℝ}

def delayCost (N d a : ℝ) :=
  3 * N ^ (2*d - 2*a) + 2 * N ^ (-(1:ℝ)/50)

lemma recent_product (R : Trial A) {l : Edge A.n} (recn : R.G.recent R.L l)
    {x : ℝ} (hx : x ≤ R.G.w l) :
    R.G.Δ * x ≤ R.N ^ (-(1:ℝ)/50) := by
  refine (mul_le_mul_of_nonneg_left (hx.trans recn.1)
    (Real.rpow_nonneg R.nn.le (-(3/100:ℝ)))).trans ?_
  rw [← Real.rpow_add R.nn]
  have t := R.L.sigma_le_ten_neg10
  norm_num at t
  exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith only [t])

lemma recent_move (R : Trial A) {l : Edge A.n} (recn : R.G.recent R.L l)
    (d : R.N ^ (-R.L.a/2) < R.G.star l) (ht : t ∉ recentBad R l) :
    |max t 0 - R.medianPin l| ≤ 2 * R.G.Δ := by
  have tv : |t - recentCentre R l| ≤ R.G.Δ := le_of_not_gt ht
  have mv : |R.middle l - recentCentre R l| ≤ R.G.Δ :=
    le_of_not_gt (R.middle_recent recn d)
  rw [abs_sub_comm] at mv
  exact (positive_contract _ _).trans ((abs_sub_le t (recentCentre R l) _).trans
    ((add_le_add tv mv).trans_eq (two_mul _).symm))

namespace Chord
variable (p : Chord R H C e a)
include p

lemma middle_iq (m : f ∈ C) (h : t ∈ R.interquartile (edgeOf R H f)) :
    |max t 0 - R.medianPin (edgeOf R H f)| ≤ p.delay := by
  let l := edgeOf R H f
  have v : R.middle l ∈ R.interquartile l :=
    ⟨(R.G.extra l).quantile_mono (by norm_num), (R.G.extra l).quantile_mono (by norm_num)⟩
  exact (positive_contract _ _).trans ((abs_le.mpr
    ⟨by rw [_root_.neg_le,neg_sub]; exact sub_le_sub v.2 h.1, sub_le_sub h.2 v.1⟩).trans
    (p.width m))

lemma local_shift (b : R.PinFacts bg i) (s : R.Stopped) (ha : a ≤ 1/10)
    (m : f ∈ C) (ht : t ∉ edgeException R (edgeOf R H f) (d2 bg))
    (hmid : ¬ R.G.isolated R.L (edgeOf R H f) →
      R.G.star (edgeOf R H f) ≤ R.N ^ (-R.L.a/2) →
      t ∈ R.interquartile (edgeOf R H f)) :
    |max t 0 - R.medianPin (edgeOf R H f)| * W R H e ≤
      2 * R.N ^ (2*d2 bg) * (p.delay * W R H e) + 2 * R.N ^ (-(1:ℝ)/50) := by
  let l := edgeOf R H f
  have pos := R.G.ww (edgeOf R H e)
  have pos' : 0 ≤ W R H e := pos.le
  have nn := p.delay_nn
  have base := Real.rpow_pos_of_pos R.nn (2*d2 bg)
  have aux : |max t 0 - R.medianPin l| ≤ 2 * R.N ^ (2*d2 bg) * p.delay ∨
      |max t 0 - R.medianPin l| * W R H e ≤ 2 * R.N ^ (-(1:ℝ)/50) := by
    by_cases iso : R.G.isolated R.L l
    · left
      have h0 := p.heavy_all m ha
      have rel := p.width_bound m s ha iso
      have h1 := R.center_bound_pi_of_not_edgeException iso h0 ht
      have h2 := b.median_centre s iso h0
      rw [abs_sub_comm] at h2
      have h3 := rel.trans (mul_le_mul_of_nonneg_right b.Ksmall nn)
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg R.nn.le (d2 bg))
      have sum := (abs_sub_le (max t 0) (R.G.τ l) (R.medianPin l)).trans
        (add_le_add (h1.trans h4) (h2.trans h4))
      refine sum.trans_eq ?_
      rw [show 2*d2 bg = d2 bg + d2 bg from two_mul _, Real.rpow_add R.nn]
      ring
    · by_cases hd : R.G.star l ≤ R.N ^ (-R.L.a/2)
      · left
        refine (p.middle_iq m (hmid iso hd)).trans (le_mul_of_one_le_left nn ?_)
        have u := Real.one_le_rpow R.one (show 0 ≤ 2*d2 bg by linarith only [d2_pos bg])
        linarith only [u]
      · right
        have recn := ((R.proposition_local s).classes l).resolve_left iso
        have rec' := recn.resolve_left hd
        have d := lt_of_not_ge hd
        have shift := recent_move R rec' d (edgeException_recent R _ rec' d ht)
        refine (mul_le_mul_of_nonneg_right shift pos').trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (recent_product R rec' (p.least _ m)) (by norm_num)
  rcases aux with u | u
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (Real.rpow_nonneg R.nn.le _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right u pos'
  · exact le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (mul_nonneg nn pos')) u

lemma total_shift (b : R.PinFacts bg i) (s : R.Stopped) (ha : a ≤ 1/10)
    (m : f ∈ C) (ht : t ∉ edgeException R (edgeOf R H f) (d2 bg))
    (hmid : ¬ R.G.isolated R.L (edgeOf R H f) →
      R.G.star (edgeOf R H f) ≤ R.N ^ (-R.L.a/2) →
      t ∈ R.interquartile (edgeOf R H f)) :
    |max t 0 - R.medianPin (edgeOf R H e)| * W R H e ≤ delayCost R.N (d2 bg) a := by
  have u := p.local_shift b s ha m ht hmid
  have pos' : 0 ≤ W R H e := (R.event_pos _).le
  have upper := mul_le_mul_of_nonneg_right
    ((abs_sub_le (max t 0) (R.medianPin (edgeOf R H f)) _).trans
      (add_le_add le_rfl (p.med_diff m))) pos'
  rw [add_mul] at upper
  have base := Real.one_le_rpow R.one (show 0 ≤ 2*d2 bg by linarith only [d2_pos bg])
  have sp : p.delay * W R H e ≤ R.N ^ (-(2*a)) := p.span
  have ss := mul_le_mul_of_nonneg_left sp (show 0 ≤ 2 * R.N ^ (2*d2 bg) by linarith)
  have kk := le_mul_of_one_le_left (Real.rpow_nonneg R.nn.le (-(2*a))) base
  unfold delayCost
  rw [sub_eq_add_neg (2*d2 bg),Real.rpow_add R.nn]
  linarith only [upper,u,sp,ss,kk]

end Chord
end SyncPin
end
end NewtonI.Physical

import CoulombR3.Section3.PinsLocal
import CoulombR3.Section3.PinsMargins
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}


variable {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams}
  {A d M : ℝ} {e : LocalEdge P}


lemma band_bad (t : ℝ) :
    (centralBand B u e t)ᶜ = {x | t * u.width B e < |x-u.centre B e|} := by
  ext x; simp [centralBand]

lemma late_bad :
    (recentBand B A e)ᶜ =
      {x | P.N^(-(3/100:ℝ)) < |x-location B A e|} := by
  ext x
  simp only [recentBand,short,mem_compl_iff,mem_Icc,mem_ofPred_eq,← not_le,abs_le]
  constructor <;> intro h k <;> apply h <;> constructor <;> linarith [k.1,k.2]

/-- No stamp or selected graph enters these exclusions. -/
structure Timetable (P : GroupSystem n) (B : ExtendedBackground)
    (u : Calibration) (p : LocalTestParams) (A d M : ℝ) : Prop where
  h0 : P.t₀ = 0
  maxTime : P.t₁ ≤ B.T
  size : P.N = n
  large : 3 ≤ P.N
  pos : 0 < A
  decay : 0 < d
  bin : ∀ ν ≥ d, 2*P.N^d*P.N^(-(2*ν)) < blockLen B.T P.N
  law : ∀ e : LocalEdge P, ActualLaw B A e
  span : ∀ e : LocalEdge P, recent B u p e → isSpan B A e (location B A e)
  rare : ∀ e : LocalEdge P, (lawOf B A e).real (exceptions B u p A d e) ≤ P.N^(-d)*weight B A e
  tail : ∀ e : LocalEdge P, centred B u A e →
    (lawOf B A e).real (centralBand B u e M)ᶜ ≤ weight B A e / 100
  peak : ∀ e : LocalEdge P, (∃ F, u.peak B e = some F) ↔ e.IsolatedAtSpeed B.toVlasovBackground u.ε
  high : ∀ e : LocalEdge P, P.N^(7/10:ℝ) < weight B A e →
    u.radiusAt B e * e.initialScale ≤ P.N^(-(4/5):ℝ)


theorem first_window (B : ExtendedBackground) (p : LocalTestParams) (hA : 0 < A) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {P : GroupSystem k} (e : LocalEdge P),
      N₀ ≤ P.N → P.t₀ = 0 → P.t₁ ≤ B.T →
      P.N ^ (-p.a/2) < (e.dStar B.Tbar).real univ →
      e.outsideMass B.T B.Tbar A ≤ P.N^(-(1/1000:ℝ)) →
      isSpan B A e (location B A e) := by
  have ex : 0 < 1/1000-p.a/2 := by rw [p.a_eq]; have hh := p.hlam_lt; norm_num at hh; linarith
  obtain ⟨N₀,h⟩ := eventually_atTop.mp ((eventually_ge_atTop (3:ℝ)).and
    (eventually_log_lt_power ex (show 0 < 10*A by positivity)))
  refine ⟨N₀,?_⟩
  intro k P e hn h0 hs hd ho
  obtain ⟨n3,b⟩ := h P.N hn
  have law := omega_law e h0 B.hT B.hTbar hA n3
  have l := log_pos_of_three_le n3
  have hp := P.hN
  let _ := law.finite
  let _ := law.null
  have u := hd.trans_le (dstar_le e h0 B.hT B.hTbar hA n3 hs)
  have v := mul_lt_mul_of_pos_right b (Real.rpow_pos_of_pos hp (-(1/1000:ℝ)))
  rw [← Real.rpow_add hp,show (1/1000-p.a/2)+ -(1/1000:ℝ) = -p.a/2 by ring] at v
  have frac : P.N^(-(1/1000:ℝ)) < (e.omega B.T B.Tbar A).real univ / 10 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ A*Real.log P.N by positivity)
    linarith
  let μ := e.omega B.T B.Tbar A
  let d := P.N^(-(3/100:ℝ))
  have dp : 0 ≤ d := by unfold d; positivity
  have ab : -B.Tbar ≤ B.T := by linarith [B.hTbar,B.hT]
  have c := (PrefixMass.tails μ dp).comp
    (continuous_const.prodMk continuous_id : Continuous (fun z : ℝ => (P.t₁,z)))
  have t := (firstMin_spec ab c.continuousOn).1
  obtain ⟨z,hz,eq⟩ := PrefixMass.attained μ dp ab P.t₁
  have endr := PrefixMass.Rend e B.T B.Tbar A (h0 ▸ P.ht)
  unfold PrefixMass.Rt at endr
  have r : PrefixMass.mass μ (PrefixMass.tailSet d (location B A e)) P.t₁ ≤
      P.N^(-(1/1000:ℝ)) :=
    (t.2 z hz).trans (eq.ge.trans (endr.le.trans ho))
  rw [show PrefixMass.mass μ _ P.t₁ = μ.real (PrefixMass.tailSet d (location B A e))
    from PrefixMass.Wend e B.T B.Tbar A (h0 ▸ P.ht) _] at r
  exact ⟨t.1,r,law.central (r.trans_lt frac)⟩

theorem timetable {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (avail : u.available B β) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (p : LocalTestParams) {C A c d : ℝ},
      0 < C → 0 < A → 0 < c → 0 < d → d < p.nu →
      ∃ D d₀ : ℝ, 0 < D ∧ 0 < d₀ ∧ ∀ᶠ n : ℕ in atTop, ∀ P : GroupSystem n,
      Prefix B p β γ C A c P →
      Timetable P B u p A d M ∧
      ∃ X : PhysicalLocalConclusion P B p A u.ε D d₀, X.profile = u.peak B ∧
        ∀ e : LocalEdge P, P.N^(-p.chi) ≤ u.angle B e → P.N^(-1/10:ℝ) ≤ weight B A e := by
  obtain ⟨m,hm,tail⟩ := centre_tails B.hT B.hTbar u.hr u.hc u.hC u.hq
  refine ⟨m,hm,?_⟩
  intro p C A c d hC ha hc hd hd'
  have l := p.hlam_lt
  norm_num at l
  obtain ⟨Nt,ht⟩ := tail ha hd (by linarith [p.hnu_lt])
  obtain ⟨Nr,hr⟩ := first_window B p ha
  obtain ⟨D,d₀,hD,h₀,cl⟩ := calibrated u avail p hβ hβγ hγ hC ha hc
  refine ⟨D,d₀,hD,h₀,?_⟩
  filter_upwards [cl,point_rare B p hβ hβγ hγ hC hc ha hd,eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop Nt),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop Nr),
    tendsto_natCast_atTop_atTop.eventually (shift_cost B.hT hd),
    tendsto_natCast_atTop_atTop.eventually (recent_cost p ha hd')] with n base pt n3 nt nr shift cost
  intro P pref
  obtain ⟨X,hx,ag⟩ := base P pref
  refine ⟨?_,X,hx,ag⟩
  have point := pt P pref
  obtain ⟨_,_,_,_,_,sys,_⟩ := pref
  have h0 := sys.2.2.1
  have en := sys.2.2.2.2.1
  have hs := sys.2.2.2.1.trans_le sys.2.1
  have n3' : 3 ≤ P.N := by rw [en]; exact_mod_cast n3
  have law (e : LocalEdge P) : ActualLaw B A e := omega_law e h0 B.hT B.hTbar ha n3'
  have peak := X.isolated_iff
  rw [hx] at peak
  have sp (e : LocalEdge P) (h : recent B u p e) : isSpan B A e (location B A e) := by
    have out := ((X.classification e).resolve_left h.1).resolve_left (not_le.mpr h.2)
    exact hr e (by rw [en]; exact nr) h0 hs h.2 out.2
  have aux (e : LocalEdge P) (h : centred B u A e) :
      (lawOf B A e).real (centralBand B u e (P.N^d))ᶜ ≤ P.N^(-d)*weight B A e/4 ∧
      (lawOf B A e).real (centralBand B u e m)ᶜ ≤ weight B A e/100 ∧
      (P.N^(7/10:ℝ) < weight B A e → u.radiusAt B e * e.initialScale ≤ P.N^(-(4/5):ℝ)) := by
    obtain ⟨F,f⟩ := (peak e).mpr h.1
    obtain ⟨q,a,b,c,_,r,_⟩ := u.peak_fits f
    rw [band_bad,band_bad]
    simp only [Calibration.width,Calibration.centre,Calibration.radiusAt,f,Option.elim_some,← q]
    exact ht e F (by rw [en]; exact nt) hs a b c r h.2
  refine ⟨h0,hs,en,n3',ha,hd,?_,law,sp,?_,fun e he => (aux e he).2.1,peak,?_⟩
  · rw [en]; exact shift
  · intro e
    apply combined (law e) (point e) (fun h => (aux e h).1)
    intro h
    rw [late_bad]
    refine (sp e h).2.1.trans ?_
    have v := h.2.trans_le (dstar_le e h0 B.hT B.hTbar ha n3' hs)
    rw [en] at v ⊢
    exact cost _ v
  intro e heavy
  have a := X.heavy e ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ P.N)
    (show 2*p.lam ≤ 7/10 by linarith)).trans heavy.le)
  exact (aux e ⟨a,(Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ P.N)
    (by norm_num : (-1/10:ℝ) ≤ 7/10)).trans heavy.le⟩).2.2 heavy


end
end CoulombR3.Section3.Pins

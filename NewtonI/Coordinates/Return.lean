import NewtonI.Coordinates.Prefix

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
open Exterior NewtonI.Append NewtonI.Words Trial
variable {R S : Trial A} {CdaggerD : ℝ} {herr : 0 < err}

theorem control_both_labels {ch : FixedChoice bg err herr}
    (s : Tuned bg ch Mp CdaggerD A.n)
    (hm : Matches bg A A.n)
    (a : PrefixOK R ch CdaggerD) (b : PrefixOK S ch CdaggerD)
    (hx : R.ExteriorLabels S H.verts) :
    (Chosen R ch CdaggerD H → Chosen S ch CdaggerD H →
      Nonempty (Control H (twin R S) (backflow R bg))) ∧
    (R.DeepSet H → S.DeepSet H → Nonempty (Control H (twin R S) (backflow R bg))) := by
  have ev := s.base
  have hb := a.scale
  have hqR := a.choice
  have hqS := b.choice
  have hrR := a.rankOK
  have hrS := b.rankOK
  have hsafeR := a.cycles
  have hsafeS := b.cycles
  have hA0R := a.clock
  have stR := a.star
  have stS := b.star
  have wrd := a.word b s hm
  have hpack := ev.family.bounds hm hb R S hqR hqS hA0R
  have hNeq : R.N = (A.n : ℝ) := rfl
  have tR := cycleData_of_rank R bg ch ev hm hqR hrR hsafeR hA0R hb S hqS
  have tS := cycleData_of_rank S bg ch ev hm hqS hrS hsafeS
    (wrd.cost.symm.trans hA0R) hb R hqR
  have hsc0 := Scale.mono_C ev.scale
    (show 0 ≤ complexity (ranks bg err herr).r (Mstop bg)
        (Sync.size (ranks bg err herr).g (bCyc bg)) by
      unfold complexity Route.cost
      positivity)
    ch.hComp
  have hsc : Scale (ranks bg err herr).K (ranks bg err herr).r
      ⌈ch.c * Real.log R.N⌉₊ (ranks bg err herr).δ R.N ch.c ch.B
      (complexity (ranks bg err herr).r (Mstop bg)
        (Sync.size (ranks bg err herr).g (bCyc bg)))
      (alpha bg) (eps bg err) := by
    simpa [hNeq] using hsc0
  have hFac : ∀ m ∈ Finset.Icc 1 ⌈ch.c * Real.log R.N⌉₊,
      R.factWeight (ranks bg err herr) ch.c (C8of bg err CdaggerD) m ≤
        R.N ^ (if ⌈ch.c * Real.log R.N⌉₊ ≤ m then (-40 : ℝ) else eps bg err) :=
    hpack.2.2.1
  refine ⟨?_, ?_⟩
  · intro a b
    have selR := a.selected
    have selS := b.selected
    obtain ⟨HR,hHR,hBR⟩ := a.boundary
    obtain ⟨HS,hHS,hBS⟩ := b.boundary
    obtain ⟨meas,bd,ret,sol⟩ := p_outside_selected_real_labels (CdaggerD := CdaggerD) R S bg herr rfl rfl ch.hc
      ch.hTen ch.hTwenty ch.hMu ch.hM ch.hMbd ch.hPrice ch.hComp ch.hAd
      ev.diagSize ev.extra ev.powTwo ev.blocks ev.count ev.size hm hb hqR hqS hA0R
      hpack.2.1 hFac wrd tR tS hsc stR stS selR selS HR HS hHR hHS hBR hBS hx
    exact control_of_outside meas (fun _ _ => ENNReal.toReal_nonneg) bd ret sol
  · intro hdR hdS
    have hboost : bg.boost * Real.log R.N ≤
        R.N ^ (eps bg err / 2 - 2 * cf bg err) := by
      simpa [hNeq] using ev.boostHalf
    have hboostζ : bg.boost * Real.log R.N ≤
        R.N ^ (zeta bg - deltaStar bg - 2 * cf bg err) := by
      simpa [hNeq] using ev.boostZeta
    obtain ⟨meas,bd,ret,sol⟩ := p_outside_deep_real_labels (CdaggerD := CdaggerD) R S bg herr rfl rfl ch.hc
      ch.hTen ch.hTwenty ch.hMu ch.hM ch.hMbd ch.hPrice ch.hComp ch.hAd
      ev.diagSize ev.extra ev.powTwo ev.blocks ev.count ev.size hm hb hqR hqS hA0R
      hpack.2.1 hFac wrd tR tS hsc hrR hrS stR stS hdR hdS
      ((ev.graphs (A := A) rfl R hrR).2.1)
      ((ev.graphs (A := A) rfl S hrS).2.1)
      hboost hboostζ hx
    exact control_of_outside meas (fun _ _ => ENNReal.toReal_nonneg) bd ret sol

/- Specializations to identical exterior phases. -/
theorem control_both {ch : FixedChoice bg err herr}
    (s : Tuned bg ch Mp CdaggerD A.n)
    (hm : Matches bg A A.n)
    (a : PrefixOK R ch CdaggerD) (b : PrefixOK S ch CdaggerD)
    (hx : ∀ i, i ∉ H.verts → R.P.x i = S.P.x i) :
    (Chosen R ch CdaggerD H → Chosen S ch CdaggerD H →
      Nonempty (Control H (twin R S) (backflow R bg))) ∧
    (R.DeepSet H → S.DeepSet H → Nonempty (Control H (twin R S) (backflow R bg))) :=
  control_both_labels s hm a b (Trial.ext_init R S H.verts hx)

end
end NewtonI.Coordinates

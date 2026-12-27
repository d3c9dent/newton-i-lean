import NewtonI.Outside.Return
import NewtonI.Parameters.Main

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open Passage Local Cover Series NewtonI.Append NewtonI.Words Timing
open Pair Weights Particles Prefix Trial
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A)

lemma smallTrees_of_le {k k' : ℕ} {d : ℝ} (hk : k' ≤ k)
    (h : R.smallTrees k d) : R.smallTrees k' d :=
  fun J hc ha hn => h J hc ha (hn.trans hk)

/-- Cycle data of `p:outside`, with the tree bound read from rank control. -/
lemma cycleData_of_rank (bg : Background) {err C9 CdaggerD : ℝ} {herr : 0 < err}
    (ch : FixedChoice bg err herr)
    (ev : EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD A.n)
    (hm : Matches bg A A.n)
    (hqR : R.q = qChoice bg err herr)
    (hr : R.rankControl (ranks bg err herr) ch.c ch.B)
    (hsafe : R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg))
    (hA0R : R.P.a.A₀ = ch.A₀)
    (hb : A.b = (qChoice bg err herr).b A.n)
    (S : Trial A) (hqS : S.q = qChoice bg err herr) :
    R.CycleData (ranks bg err herr).g (zeta bg) (dTree bg err) (aCyc bg) (bCyc bg) := by
  have hlam : R.L.lam = lam bg := by
    simp [Trial.L, hqR, qChoice, settings, testParams]
  have htreeK := (ev.graphs (A := A) rfl R hr).1
  have hsize : Sync.size (ranks bg err herr).g (bCyc bg) = kCyc bg := by
    simp [kCyc, ranks_g bg err herr]
  have hle : kCyc bg ≤ k1 bg err := k1_ge_size bg err
  refine
    { cutoff := by
        rw [hlam]
        simp [zeta]
      small := zeta_small bg
      pos := dTree_pos bg herr
      tiny := ch.hTree
      first := aCyc_pos bg
      gap := aCyc_lt_b bg
      low := by
        rw [hlam]
        exact bCyc_lt bg
      pay := ?_
      tree := ?_
      safe := ?_ }
  · have hlag := (ev.family.bounds hm hb R S hqR hqS hA0R).1
    simpa [Trial.lagCost] using hlag
  · simpa [hsize] using smallTrees_of_le R hle htreeK
  · simpa [hsize] using hsafe

/-- Simultaneous selection closes both real forms of `p:outside`. -/
theorem p_outside_closed (bg : Background) {err C9 CdaggerD : ℝ}
    (herr : 0 < err) (hC9 : 1 ≤ C9) (hCd : 2 ≤ CdaggerD) :
    ∃ ch : FixedChoice bg err herr,
      ∀ n ≥ ch.N0, EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD n ∧
        ∀ {A : Cover.Family} (R S : Trial A) {H : (Complete A.n).Subgraph},
          A.n = n →
          Matches bg A A.n →
          A.b = (qChoice bg err herr).b A.n →
          R.q = qChoice bg err herr →
          S.q = qChoice bg err herr →
          R.P.a.A₀ = ch.A₀ →
          R.WordData S stepK CdaggerD (dg bg err) →
          R.rankControl (ranks bg err herr) ch.c ch.B →
          S.rankControl (ranks bg err herr) ch.c ch.B →
          R.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg) →
          S.cycleSafe (kCyc bg) (aCyc bg) (bCyc bg) →
          R.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err) →
          S.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err) →
          (∀ i, i ∉ H.verts → R.P.x i = S.P.x i) →
          let P := ranks bg err herr
          (Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B R.N
              (R.marked P.ν) H R.eventW R.partW →
            Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B S.N
              (S.marked P.ν) H S.eventW S.partW →
            ∀ (HR HS : Chart A), HR.1.sub = H → HS.1.sub = H →
              R.Boundary P ch.c ch.B (alpha bg) (eps bg err) HR →
              S.Boundary P ch.c ch.B (alpha bg) (eps bg err) HS →
              (∀ i, Measurable (outsideMajorant R S H P ch.c (Mstop bg) (xi bg err) false i)) ∧
              (∀ i t, t ∈ R.commonSet S →
                outsideMajorant R S H P ch.c (Mstop bg) (xi bg err) false i t ≤
                  R.N ^ (2 : ℝ)) ∧
              (∫ t in R.commonSet S,
                  ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
                    if j ∈ H.verts then 0 else
                      R.kernel S (R.label s(i, j)) (S.label s(i, j)) t *
                        outsideMajorant R S H P ch.c (Mstop bg) (xi bg err) false j t) ≤
                R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2) ∧
              ∀ zin : Fin A.n → ℝ → R3,
                (∀ i ∈ H.verts, Measurable (zin i)) →
                (∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) →
                ∃ U : R.Exterior S H,
                  (∀ i ∈ H.verts, U.z i = zin i) ∧
                  (∀ V : R.Exterior S H, (∀ i ∈ H.verts, V.z i = zin i) →
                    ∀ i t, t ∈ R.commonSet S → U.z i t = V.z i t) ∧
                  ∀ i t, t ∈ R.commonSet S →
                    ‖U.z i t‖ ≤
                      outsideMajorant R S H P ch.c (Mstop bg) (xi bg err) false i t) ∧
          (R.DeepSet H → S.DeepSet H →
            (∀ i, Measurable (outsideMajorant R S H P ch.c (Mstop bg) (xi bg err) true i)) ∧
            (∀ i t, t ∈ R.commonSet S →
              outsideMajorant R S H P ch.c (Mstop bg) (xi bg err) true i t ≤
                R.N ^ (2 : ℝ)) ∧
            (∫ t in R.commonSet S,
                ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n,
                  if j ∈ H.verts then 0 else
                    R.kernel S (R.label s(i, j)) (S.label s(i, j)) t *
                      outsideMajorant R S H P ch.c (Mstop bg) (xi bg err) true j t) ≤
              R.N ^ (-min (alpha bg) (R.L.chi / 5) / 2) ∧
            ∀ zin : Fin A.n → ℝ → R3,
              (∀ i ∈ H.verts, Measurable (zin i)) →
              (∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) →
              ∃ U : R.Exterior S H,
                (∀ i ∈ H.verts, U.z i = zin i) ∧
                (∀ V : R.Exterior S H, (∀ i ∈ H.verts, V.z i = zin i) →
                  ∀ i t, t ∈ R.commonSet S → U.z i t = V.z i t) ∧
                ∀ i t, t ∈ R.commonSet S →
                  ‖U.z i t‖ ≤
                    outsideMajorant R S H P ch.c (Mstop bg) (xi bg err) true i t) := by
  obtain ⟨ch, hch⟩ := simultaneous_selection bg herr hC9 hCd
  refine ⟨ch, ?_⟩
  intro n hn
  refine ⟨hch n hn, ?_⟩
  intro A R S H hnA hm hb hqR hqS hA0R wrd hrR hrS hsafeR hsafeS stR stS hx
  subst hnA
  have ev := hch A.n hn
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
  · intro selR selS HR HS hHR hHS hBR hBS
    exact p_outside_selected_real (CdaggerD := CdaggerD) R S bg herr rfl rfl ch.hc
      ch.hTen ch.hTwenty ch.hMu ch.hM ch.hMbd ch.hPrice ch.hComp ch.hAd
      ev.diagSize ev.extra ev.powTwo ev.blocks ev.count ev.size hm hb hqR hqS hA0R
      hpack.2.1 hFac wrd tR tS hsc stR stS selR selS HR HS hHR hHS hBR hBS hx
  · intro hdR hdS
    have hboost : bg.boost * Real.log R.N ≤
        R.N ^ (eps bg err / 2 - 2 * cf bg err) := by
      simpa [hNeq] using ev.boostHalf
    have hboostζ : bg.boost * Real.log R.N ≤
        R.N ^ (zeta bg - deltaStar bg - 2 * cf bg err) := by
      simpa [hNeq] using ev.boostZeta
    exact p_outside_deep_real (CdaggerD := CdaggerD) R S bg herr rfl rfl ch.hc
      ch.hTen ch.hTwenty ch.hMu ch.hM ch.hMbd ch.hPrice ch.hComp ch.hAd
      ev.diagSize ev.extra ev.powTwo ev.blocks ev.count ev.size hm hb hqR hqS hA0R
      hpack.2.1 hFac wrd tR tS hsc hrR hrS stR stS hdR hdS
      ((ev.graphs (A := A) rfl R hrR).2.1)
      ((ev.graphs (A := A) rfl S hrS).2.1)
      hboost hboostζ hx

end
end NewtonI.Physical

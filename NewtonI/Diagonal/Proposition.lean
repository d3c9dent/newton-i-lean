import NewtonI.Diagonal.Uniform
import NewtonI.Diagonal.JointPassage
import NewtonI.Diagonal.SelectedPath
import NewtonI.Diagonal.JoinCommon
import NewtonI.Diagonal.Regular
import NewtonI.Outside.Deep
import CoulombR3.Section3.DiagonalTheorem

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
open NewtonI.Diagonal
open NewtonI.Append Cover Series
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {P : Ranks} {H : (Complete A.n).Subgraph}
variable {c B α ε k T C Lmass A₀ U ν d₀ Cdagger ξ : ℝ}

/-- Non-tiny marked joints: the two-centre passage case of `p:diag`. -/
def markedPassage (ν : ℝ) (e : PairId A.n) :=
  R.markedJoint S ν e ∧ R.nonTiny e ∧ S.nonTiny e

/-- Uniform diagonal expansion from the split two-centre bound.
Exterior edges use the fixed surcharge constant `2k`. The unique internal
joint edge pays `jointFee k` times the fusion mass once. -/
theorem uniform_diag
    (wrd : R.WordData S k Cdagger d₀)
    (hk : 0 ≤ k)
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hA0 : A₀ = R.P.a.A₀)
    (hcmp : k * (R.secantC S * (1+Cdagger)) ≤ 2 * Lmass)
    (hcl : R.CrossLight S H ε)
    (hang : 2*ε < 1/3 - 3*R.L.chi)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexpS : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hN : R.N = S.N)
    (hL : 0 < Lmass) (hA : 0 < A₀)
    (Fm : Finset (PairId A.n))
    (q : RangeData (rulesOf (R := R) (H := H) (P := P) Fm c) P.r)
    (bagR : ∀ (J : Family (Fin A.n)) {x y : Fin A.n}
      {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y},
      Along (rulesOf (R := R) (H := H) (P := P) Fm c) J Q →
      RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
        J P.r P.g R.N c ε α R.eventW)
    (bagS : ∀ (J : Family (Fin A.n)) {x y : Fin A.n}
      {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y},
      Along (rulesOf (R := R) (H := H) (P := P) Fm c) J Q →
      RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
        J P.r P.g R.N c ε α S.eventW)
    (fact : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T (2 * k) Lmass R.N ε)
    (hC : 0 ≤ 2 * k)
    (hu : 0 ≤ U) (hn : 2 ≤ R.N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνR : ν ≤ R.L.nu) (hνS : ν ≤ S.L.nu)
    (hU : jointFee (A := A) k *
      (k * 4 * (R.N^(3*ν) * R.K^3 + S.N^(3*ν) * S.K^3)) ≤
      U * R.N^(3*ν))
    (count : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) U T) ≤ R.N^ε) :
    Uniform (rulesOf (R := R) (H := H) (P := P) Fm c)
      (R.commonTime S) T R.N ε ν (R.diagKernel S k) (R.markedPassage S ν) := by
  intro a b Q J tr ν' hν' hj u Sτ ht E inst inst' M clock x v X W eq hx hv
  let r : Rules (Fin A.n) :=
    rulesOf (R := R) (H := H) (P := P) Fm c
  have bag := join_restricted (P := P) (c := c) (ε := ε) (α := α)
    (fun e => (R.event_pos e).le) (fun e => (S.event_pos e).le)
    (bagR J tr) (bagS J tr)
  let kp := pulled u (R.diagKernel S k)
  let Cp := R.pullCenters S u
  have mkp : ∀ e, Measurable (kp e) := fun e =>
    ((u e).bound (R.diagKernel S k e) (R.diagKernel_meas S k e) 0 Sτ).1
  have finite : ∀ e ∈ J, NewtonI.Words.moment kp Cp Sτ e ≠ ⊤ :=
    fun e _ => R.pull_finite S u hk e Sτ
  have hext : ∀ e ∈ J, e ∉ edges r.H →
      NewtonI.Words.surcharge kp Cp Sτ 1 ∅ e ≤
        ENNReal.ofReal (Real.exp (4 * (2 * k))) := by
    intro e he hout
    have hout' : e ∈ Diagonal.outer r J := by
      simpa [Diagonal.outer] using And.intro he hout
    have hreg := R.crossing_regular S wrd hcl hang (rfl : r.H = H) tr hout'
    have hd : ¬ e.IsDiag :=
      (⊤ : SimpleGraph (Fin A.n)).not_isDiag_of_mem_edgeSet (tr.proper _ he)
    have hs := R.surcharge_regular S hk hd hreg
    have hp := R.surcharge_pull S u hk e Sτ
    refine hp.trans (hs.trans ?_)
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  have hmass : ∀ e ∈ J, e ∉ edges r.H →
      (∫⁻ t in Icc 0 Sτ, kp e t) ≤
        ENNReal.ofReal ((2 * (Lmass * A₀ * Real.log R.N)) * R.joinedW S e) := by
    intro e he hout
    have hout' : e ∈ Diagonal.outer r J := by
      simpa [Diagonal.outer] using And.intro he hout
    have hm := R.mass_outer S sR sS tR tS hz hk hA0 hcmp hcl hCd
      hdfR hdfS hexp hexpS hN (rfl : r.H = H) tr hout'
    exact (R.pull_mass S u e Sτ).trans hm
  have hjoint : ∀ e ∈ J, e ∈ edges r.H →
      NewtonI.Words.surcharge kp Cp Sτ 1 ∅ e * (∫⁻ t in Icc 0 Sτ, kp e t) ≤
        ENNReal.ofReal (U * R.N^(3*ν')) := by
    intro e he hin
    obtain ⟨hνe, hpass⟩ := hj e he hin
    have hd : ¬ e.IsDiag := hpass.1.1
    have hf := R.fuse_of_joint S hνR hνS hpass.1
    have hsurch := (R.surcharge_pull S u hk e Sτ).trans
      (R.surcharge_one_fee S wrd hd hpass.2.1 hpass.2.2)
    have hmassJ := (R.pull_mass S u e Sτ).trans
      (R.joint_mass S sR sS hk hd hf.1 hf.2 hpass.1.2.1 hpass.1.2.2)
    refine (mul_le_mul' hsurch hmassJ).trans ?_
    have hfee : 0 ≤ Focus.base k * ((2 ^ Focus.power k) ^ 2 * A.b) := by
      simpa [jointFee] using jointFee_nn (A := A) hk
    rw [← ENNReal.ofReal_mul hfee, hνe]
    exact ENNReal.ofReal_le_ofReal (by simpa [jointFee] using hU)
  have hw : ∀ e, 0 ≤ R.joinedW S e := fun e => R.joinedW_nn S e
  have vn : 0 ≤ ν' := by rcases hν' with rfl | rfl <;> simp_all
  have vu : ν' ≤ 1 := by rcases hν' with rfl | rfl <;> linarith
  obtain ⟨L', hL', hbnd⟩ := R.diagKernel_limited S hk
  have bk : Limited (R.diagKernel S k) (R.commonTime S) := ⟨L', hL', hbnd⟩
  have hk1 : 1 ≤ r.K :=
    Nat.le_trans (by decide : (1 : ℕ) ≤ 10) (by simpa [r, rulesOf] using P.hk)
  have hg : r.g = firstRank (K := r.K) hk1 r.δ (-30) := by
    simp [r, rulesOf, Ranks.g]
  exact elapsed_bound_split_common (Cext := 2 * k) (L := Lmass) (A := A₀) (U := U)
    (ν := ν') tr q hg rfl mkp Cp hw bag fact hC hL hA hu ht hn he he1 ha hnε vn vu count
    finite hext hmass hjoint eq hx hv
    (transfer_bounded u J Sτ bk)

/-- Selected path concatenation, non-tiny joint passage, and binary joint
transfer, as in `p:diag`. -/
theorem proposition_diag_selected
    (wrd : R.WordData S k Cdagger d₀)
    (hk : 0 ≤ k)
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hA0 : A₀ = R.P.a.A₀)
    (hcmp : k * (R.secantC S * (1+Cdagger)) ≤ 2 * Lmass)
    (hcl : R.CrossLight S H ε)
    (hang : 2*ε < 1/3 - 3*R.L.chi)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexpS : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hN : R.N = S.N)
    (hL : 0 < Lmass) (hA : 0 < A₀)
    (Fm : Finset (PairId A.n))
    (q : RangeData (rulesOf (R := R) (H := H) (P := P) Fm c) P.r)
    (bagR : ∀ (J : Family (Fin A.n)) {x y : Fin A.n}
      {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y},
      Along (rulesOf (R := R) (H := H) (P := P) Fm c) J Q →
      RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
        J P.r P.g R.N c ε α R.eventW)
    (bagS : ∀ (J : Family (Fin A.n)) {x y : Fin A.n}
      {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y},
      Along (rulesOf (R := R) (H := H) (P := P) Fm c) J Q →
      RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
        J P.r P.g R.N c ε α S.eventW)
    (factJ : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T (2 * k) Lmass R.N ε)
    (hu : 0 ≤ U) (hn : 2 ≤ R.N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνR : ν ≤ R.L.nu) (hνS : ν ≤ S.L.nu)
    (hU : jointFee (A := A) k *
      (k * 4 * (R.N^(3*ν) * R.K^3 + S.N^(3*ν) * S.K^3)) ≤
      U * R.N^(3*ν))
    (countJ : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) U T) ≤ R.N^ε)
    (ht : R.commonTime S ≤ T)
    (readyR : R.DiagReady P c B α ξ (diagCost A))
    (readyS : S.DiagReady P c B α ξ (diagCost A))
    (hAllow : Allowance R.N c ξ)
    (hpow : A.b ^ diagPower A ≤ R.N ^ (ξ / 8))
    (hξε : ξ ≤ ε) :
    Propagation H (R.commonTime S) T R.N ε ν (R.diagKernel S k)
      (R.markedPassage S ν) ∧
    (∀ i j : Fin A.n, H.Adj i j → R.markedJoint S ν s(i,j) →
      R.SameCell S (R.label s(i,j)) →
      ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
        let e := R.label s(i,j)
        ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).transfer t s‖ ≤
          R.N^(6*ε+3*ν) ∧
        ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).response t s‖ ≤
          R.N^(6*ε+3*ν) * |t-s|) := by
  have hC2 : 0 ≤ 2 * k := by linarith
  have u : Uniform (rulesOf (R := R) (H := H) (P := P) Fm c)
      (R.commonTime S) T R.N ε ν (R.diagKernel S k) (R.markedPassage S ν) :=
    R.uniform_diag S wrd hk sR sS tR tS hz hA0 hcmp hcl hang hCd
      hdfR hdfS hexp hexpS hN hL hA Fm q bagR bagS factJ hC2 hu hn he he1 ha hnε
      hν hν1 hνR hνS hU countJ
  obtain ⟨L', hL', hbnd⟩ := R.diagKernel_limited S hk
  have bk : Limited (R.diagKernel S k) (R.commonTime S) := ⟨L', hL', hbnd⟩
  refine ⟨propagation (r := rulesOf (R := R) (H := H) (P := P) Fm c)
    u bk (by linarith) ht, ?_⟩
  intro i j _hadj _hjnt hcell s t hs ht'
  obtain ⟨htr, hrs⟩ := R.joint_binary_dressed S readyR readyS hcell hAllow hpow
    (exteriorArms H (R.label s(i,j)).l (R.label s(i,j)).r)
    (exteriorArms H (R.label s(i,j)).r (R.label s(i,j)).l) hs ht'
  have hN1 : 1 ≤ R.N := R.one
  have hpowξ : R.N^(6*ξ) ≤ R.N^(6*ε+3*ν) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  exact ⟨htr.trans hpowξ, hrs.trans (mul_le_mul_of_nonneg_right hpowξ (abs_nonneg _))⟩

/-- Selected `p:diag` from the bag bounds supplied by `prepare_bags`. -/
theorem proposition_diag_of_selected
    (wrd : R.WordData S k Cdagger d₀)
    (hk : 0 ≤ k)
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hA0 : A₀ = R.P.a.A₀)
    (hcmp : k * (R.secantC S * (1+Cdagger)) ≤ 2 * Lmass)
    (hcl : R.CrossLight S H ε)
    (hang : 2*ε < 1/3 - 3*R.L.chi)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexpS : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hL : 0 < Lmass) (hA : 0 < A₀)
    (prep : ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
      (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      Selected P.K P.g P.r P.δ α ε P.ζ c B R.N F H w wl →
      let r : Rules U := ⟨H, F, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩
      RangeData r P.r ∧ ∀ (J : Family U) {x y : U}
        {Q : (⊤ : SimpleGraph U).Walk x y},
        Along r J Q → BagBound r J P.r R.N c ε α w)
    (selR : Selected P.K P.g P.r P.δ α ε P.ζ c B R.N (R.marked P.ν) H
      R.eventW R.partW)
    (selS : Selected P.K P.g P.r P.δ α ε P.ζ c B S.N (S.marked P.ν) H
      S.eventW S.partW)
    (hN : R.N = S.N)
    (hνPR : P.ν = R.L.nu) (hνPS : P.ν = S.L.nu)
    (hbinR : 2 * ε < 1 / 3 - 5 * R.L.nu) (hbinS : 2 * ε < 1 / 3 - 5 * S.L.nu)
    (hαR : α * (P.r : ℝ) < 1)
    (factJ : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T (2 * k) Lmass R.N ε)
    (hu : 0 ≤ U) (hn : 2 ≤ R.N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνR : ν ≤ R.L.nu) (hνS : ν ≤ S.L.nu)
    (hU : jointFee (A := A) k *
      (k * 4 * (R.N^(3*ν) * R.K^3 + S.N^(3*ν) * S.K^3)) ≤
      U * R.N^(3*ν))
    (countJ : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) U T) ≤ R.N^ε)
    (ht : R.commonTime S ≤ T)
    (readyR : R.DiagReady P c B α ξ (diagCost A))
    (readyS : S.DiagReady P c B α ξ (diagCost A))
    (hAllow : Allowance R.N c ξ)
    (hpow : A.b ^ diagPower A ≤ R.N ^ (ξ / 8))
    (hξε : ξ ≤ ε) :
    Propagation H (R.commonTime S) T R.N ε ν (R.diagKernel S k)
      (R.markedPassage S ν) ∧
    (∀ i j : Fin A.n, H.Adj i j → R.markedJoint S ν s(i,j) →
      R.SameCell S (R.label s(i,j)) →
      ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
        let e := R.label s(i,j)
        ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).transfer t s‖ ≤
          R.N^(6*ε+3*ν) ∧
        ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).response t s‖ ≤
          R.N^(6*ε+3*ν) * |t-s|) := by
  obtain ⟨qR, bagR0⟩ := R.bags_from_selected prep selR
  have prepS : ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
      (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      Selected P.K P.g P.r P.δ α ε P.ζ c B S.N F H w wl →
      let r : Rules U := ⟨H, F, ∅, ⌈c * Real.log S.N⌉₊, 0, P.K, P.g, P.δ⟩
      RangeData r P.r ∧ ∀ (J : Family U) {x y : U}
        {Q : (⊤ : SimpleGraph U).Walk x y},
        Along r J Q → BagBound r J P.r S.N c ε α w := by
    intro U _ m F H w hw wl hwl mass sel
    simpa [hN] using prep F H w hw wl hwl mass (by simpa [hN] using sel)
  obtain ⟨qS, bagS0⟩ := S.bags_from_selected prepS selS
  have hc : H.Connected := R.selected_connected (P := P) (c := c) (B := B)
    (α := α) (ε := ε) selR
  have hsmallR : exteriorRank (R.marked P.ν) H < P.g := qR.small
  have hsmallS : exteriorRank (S.marked P.ν) H < P.g := by
    simpa [rulesOf, hN] using qS.small
  have hN1 : 1 ≤ R.N := R.one
  by_cases hle : exteriorRank (R.marked P.ν) H ≤ exteriorRank (S.marked P.ν) H
  · let Fm := R.marked P.ν
    have q : RangeData (rulesOf (R := R) (H := H) (P := P) Fm c) P.r := by
      simpa [Fm, rulesOf] using qR
    have bagR : ∀ (J : Family (Fin A.n)) {x y : Fin A.n}
        {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y},
        Along (rulesOf (R := R) (H := H) (P := P) Fm c) J Q →
        RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
          J P.r P.g R.N c ε α R.eventW := by
      intro J x y Q tr
      exact restrictedBagBound_left (R := R) (H := H) (P := P) hsmallR
        (by simpa [Fm, rulesOf] using bagR0 J tr)
    have bagS : ∀ (J : Family (Fin A.n)) {x y : Fin A.n}
        {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y},
        Along (rulesOf (R := R) (H := H) (P := P) Fm c) J Q →
        RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
          J P.r P.g R.N c ε α S.eventW := by
      intro J x y Q tr
      have hun := outer_unmarked_of_along (R := R) (S := S) (H := H) (P := P)
        (c := c) sR sS hνPR hνPS hbinR hbinS hcl tr
      have trS : Along (rulesOf (R := S) (H := H) (P := P) (S.marked P.ν) c) J Q :=
        (along_congr (R := R) (S := S) (H := H) (P := P) (c := c)
          (FR := Fm) (FS := S.marked P.ν) hN).1 tr
      exact restrictedBagBound_other (R := R) (S := S) (H := H) (P := P)
        hN hc tr hun.1 hun.2 hle hsmallS hαR ha he.le hN1 (bagS0 J trS)
    exact R.proposition_diag_selected S wrd hk sR sS tR tS hz hA0 hcmp hcl hang
      hCd hdfR hdfS hexp hexpS hN hL hA Fm q bagR bagS factJ hu hn he he1 ha
      hnε hν hν1 hνR hνS hU countJ ht readyR readyS hAllow hpow hξε
  · let Fm := S.marked P.ν
    have hle' : exteriorRank (S.marked P.ν) H ≤ exteriorRank (R.marked P.ν) H :=
      le_of_not_ge hle
    have q : RangeData (rulesOf (R := R) (H := H) (P := P) Fm c) P.r := by
      simpa [Fm, rulesOf, hN] using qS
    have bagS : ∀ (J : Family (Fin A.n)) {x y : Fin A.n}
        {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y},
        Along (rulesOf (R := R) (H := H) (P := P) Fm c) J Q →
        RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
          J P.r P.g R.N c ε α S.eventW := by
      intro J x y Q tr
      have trS : Along (rulesOf (R := S) (H := H) (P := P) Fm c) J Q :=
        (along_congr (R := R) (S := S) (H := H) (P := P) (c := c)
          (FR := Fm) (FS := Fm) hN).1 tr
      exact restricted_of_bagBound (r := rulesOf (R := R) (H := H) (P := P) Fm c)
        hsmallS (by simpa [Fm, rulesOf, hN] using bagS0 J trS)
    have bagR : ∀ (J : Family (Fin A.n)) {x y : Fin A.n}
        {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y},
        Along (rulesOf (R := R) (H := H) (P := P) Fm c) J Q →
        RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
          J P.r P.g R.N c ε α R.eventW := by
      intro J x y Q tr
      have hun := outer_unmarked_of_along (R := R) (S := S) (H := H) (P := P)
        (c := c) sR sS hνPR hνPS hbinR hbinS hcl tr
      -- Reference rules are `S.marked`; the left history is the other side.
      have trR : Along (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J Q :=
        (along_congr (R := S) (S := R) (H := H) (P := P) (c := c)
          (FR := Fm) (FS := R.marked P.ν) hN.symm).1
          ((along_congr (R := R) (S := S) (H := H) (P := P) (c := c)
            (FR := Fm) (FS := Fm) hN).1 tr)
      have hunR := outer_unmarked_of_along (R := R) (S := S) (H := H) (P := P)
        (c := c) sR sS hνPR hνPS hbinR hbinS hcl trR
      -- Reindex the left bag bound from `R.marked` onto the reference rules.
      have houtF : Diagonal.outer (rulesOf (R := R) (H := H) (P := P) Fm c) J =
          Diagonal.outer (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J := by
        simp [Diagonal.outer, rulesOf]
      intro n hn j hj
      have hbags := bags_eq_of_outer_unmarked (R := R) (S := S) (H := H) (P := P)
        (c := c) (FR := Fm) (FS := R.marked P.ν) (J := J) (n := n) (j := j) (Q := Q)
        hN tr hc hun.2 (fun e he => hunR.1 e (by simpa [houtF] using he))
      have hjR : j ≤ P.r := by omega
      have hleg : j ≤ P.r - exteriorRank (R.marked P.ν) H := by omega
      have hb := bagR0 J trR n hn j hleg
      have hrate := rate_le_reference
        (rRef := rulesOf (R := R) (H := H) (P := P) Fm c)
        (rOther := rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c)
        (ε := ε) (α := α) (R := P.r) (j := j)
        (by simp [rulesOf]) (by simp [rulesOf]) hle' hjR hαR ha he.le P.hk P.hd P.hu
      have hpow := Real.rpow_le_rpow_of_exponent_le hN1 hrate
      have hsum :
          ∑ D ∈ bags (rulesOf (R := R) (H := H) (P := P) Fm c) J n j,
              ∏ e ∈ D, R.eventW e =
            ∑ D ∈ bags (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J n j,
              ∏ e ∈ D, R.eventW e := by
        rw [show bags (rulesOf (R := R) (H := H) (P := P) Fm c) J n j =
            bags (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J n j from by
          simpa [rulesOf, hN] using hbags]
      rw [hsum]
      refine hb.trans ?_
      exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    exact R.proposition_diag_selected S wrd hk sR sS tR tS hz hA0 hcmp hcl hang
      hCd hdfR hdfS hexp hexpS hN hL hA Fm q bagR bagS factJ hu hn he he1 ha
      hnε hν hν1 hνR hνS hU countJ ht readyR readyS hAllow hpow hξε

/-- Deep kernel integral at a measured vertex, using the regular secant. -/
theorem deep_kernel
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexpS : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hN : R.N = S.N)
    (i : Fin A.n) (_hi : i ∈ H.verts)
    (hsmall : ∀ j, j ∉ H.verts →
      ¬ R.P.tiny (R.label s(i,j)) ∧ ¬ S.P.tiny (S.label s(i,j)) ∧
        R.eventW s(i,j) ≤ R.N^(2*ε) ∧ S.eventW s(i,j) ≤ S.N^(2*ε)) :
    (∑ j : Fin A.n, if j ∈ H.verts then 0 else
        ∫ t in R.commonSet S, R.kernel S (R.label s(i,j)) (S.label s(i,j)) t) ≤
      ∑ j : Fin A.n, if j ∈ H.verts then 0 else
        R.secantC S * (1+Cdagger) * R.Z *
          Real.sqrt (R.eventW s(i,j) * S.eventW s(i,j)) := by
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hij
  · simp
  · obtain ⟨hb, hb', hw, hv⟩ := hsmall j hij
    have h := R.regular_secant S (Cdagger := Cdagger) (ε := ε) sR sS tR tS hz
      hb hb' (by simpa [eventW] using hw) (by simpa [eventW] using hv)
      hCd hdfR hdfS hexp hexpS hN measurableSet_Icc
      (subset_inter (R.common_left S) (R.common_right S))
    simpa [eventW] using h

/-- Numerical deep kernel bound once the exterior star weights are summed. -/
theorem deep_kernel_bound
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexpS : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hN : R.N = S.N)
    (i : Fin A.n) (hi : i ∈ H.verts)
    (hsmall : ∀ j, j ∉ H.verts →
      ¬ R.P.tiny (R.label s(i,j)) ∧ ¬ S.P.tiny (S.label s(i,j)) ∧
        R.eventW s(i,j) ≤ R.N^(2*ε) ∧ S.eventW s(i,j) ≤ S.N^(2*ε))
    (hstar : (∑ j : Fin A.n, if j ∈ H.verts then 0 else
        Real.sqrt (R.eventW s(i,j) * S.eventW s(i,j))) ≤
      R.N^(4*ε) / (R.secantC S * (1+Cdagger) * R.Z))
    (hden : 0 < R.secantC S * (1+Cdagger) * R.Z) :
    (∑ j : Fin A.n, if j ∈ H.verts then 0 else
        ∫ t in R.commonSet S, R.kernel S (R.label s(i,j)) (S.label s(i,j)) t) ≤
      R.N^(4*ε) := by
  refine (R.deep_kernel S sR sS tR tS hz hCd hdfR hdfS hexp hexpS hN i hi hsmall).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hstar hden.le
  have hsum :
      (∑ j : Fin A.n, if j ∈ H.verts then 0 else
        R.secantC S * (1+Cdagger) * R.Z *
          Real.sqrt (R.eventW s(i,j) * S.eventW s(i,j))) =
      (R.secantC S * (1+Cdagger) * R.Z) *
        ∑ j : Fin A.n, if j ∈ H.verts then 0 else
          Real.sqrt (R.eventW s(i,j) * S.eventW s(i,j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsum]
  refine hmul.trans ?_
  rw [mul_div_cancel₀ _ hden.ne']

end
end NewtonI.Physical.Trial


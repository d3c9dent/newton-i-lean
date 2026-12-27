import NewtonI.Diagonal.Cross
import NewtonI.Diagonal.Bags
import NewtonI.Diagonal.JoinCommon
import CoulombR3.Section3.DiagonalTheorem

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 20000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
open NewtonI.Diagonal
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {P : Ranks} {H : (Complete A.n).Subgraph}
variable {c B α ε k T Lmass A₀ U ν d₀ Cdagger : ℝ}

/-- Path concatenation on a selected or deep graph, using the regular
envelope with fixed first-moment constant `k`. -/
theorem path_concat_norm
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
    {x y : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y}
    (hpath : Q.IsPath) (hsub : Q.toSubgraph ≤ H)
    (bagR : ∀ (J : Family (Fin A.n)),
      Along (rulesOf (R := R) (H := H) (P := P) Fm c) J Q →
      RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
        J P.r P.g R.N c ε α R.eventW)
    (bagS : ∀ (J : Family (Fin A.n)),
      Along (rulesOf (R := R) (H := H) (P := P) Fm c) J Q →
      RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
        J P.r P.g R.N c ε α S.eventW)
    (fact : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T k Lmass R.N ε)
    (hC : 0 ≤ k)
    (hu : 0 ≤ U) (hn : 2 ≤ R.N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε)
    (count : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k U T) ≤ R.N^ε)
    (I : Fin A.n → Trip (R.commonTime S))
    (hI : totalTime I Q.support ≤ T)
    (Af : Fin A.n → Field (Fin A.n) R3)
    (cfg : ∀ v ∈ Q.support, Raw (R.diagKernel S k) (R.commonTime S) (cross H v) (Af v))
    (Rf : Fin A.n → Op (R3 × R3))
    (hRf : ∀ v ∈ Q.support, Transfer (I v) (cross H v) (Af v) (Rf v)) :
    ‖ordered Rf Q.support‖ ≤ R.N^(6*ε) := by
  let r : Rules (Fin A.n) := rulesOf (R := R) (H := H) (P := P) Fm c
  have qwalk := path_along (r := r) hpath hsub
  have raw := fun v hv => (cfg v hv).coeff
  obtain ⟨L', hL', hb⟩ := R.diagKernel_limited S hk
  have bk : Limited (R.diagKernel S k) (R.commonTime S) := ⟨L', hL', hb⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have fx : ‖x.1‖ ≤ 1 := (norm_fst_le x).trans hx.le
  have gx : ‖x.2‖ ≤ 1 := (norm_snd_le x).trans hx.le
  obtain ⟨run⟩ := chain_run hpath.support_nodup
    (fun a ha b hb => no_repeat (qwalk.old a ha) (qwalk.old b hb)) raw hRf x
  have bag := join_restricted (P := P) (c := c) (ε := ε) (α := α)
    (fun e => (R.event_pos e).le) (fun e => (S.event_pos e).le)
    (bagR _ qwalk) (bagS _ qwalk)
  let τ := totalTime I Q.support
  have env := R.path_regular_envelope (P := P) (H := H) (c := c) (U := U) S wrd
    hk sR sS tR tS hz hA0 hcmp hcl hCd hdfR hdfS hexp hexpS hang hN hpath hsub
    run.slot τ
  have hw : ∀ e, 0 ≤ R.joinedW S e := fun e => R.joinedW_nn S e
  have hk1 : 1 ≤ r.K :=
    Nat.le_trans (by decide : (1 : ℕ) ≤ 10) (by simpa [r, rulesOf] using P.hk)
  have hg : r.g = firstRank (K := r.K) hk1 r.δ (-30) := by
    simp [r, rulesOf, Ranks.g]
  have bill := elapsed_bound_common (ν := (0 : ℝ)) qwalk q hg rfl env hw bag
    fact hC hL hA hu hI hn he he1 ha hnε (by norm_num) (by norm_num) count
    run.phase fx gx
    (transfer_bounded run.slot _ τ bk)
  have htime := bill τ ⟨run.pos, le_rfl⟩
  rw [run.finish.1, run.finish.2] at htime
  have hpow : R.N ^ (6 * ε + 3 * (0 : ℝ)) = R.N ^ (6 * ε) := by ring_nf
  rw [hpow] at htime
  let Uop := ordered Rf Q.support
  have htime' : 2 * (‖(Uop x).1‖ + ‖(Uop x).2‖) ≤ R.N^(6*ε) := htime
  rw [Prod.norm_def]
  have h1 : ‖(Uop x).1‖ ≤ R.N^(6*ε) := by
    linarith [norm_nonneg (Uop x).1, norm_nonneg (Uop x).2]
  have h2 : ‖(Uop x).2‖ ≤ R.N^(6*ε) := by
    linarith [norm_nonneg (Uop x).1, norm_nonneg (Uop x).2]
  exact _root_.max_le h1 h2

theorem path_concat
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
    (fact : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T k Lmass R.N ε)
    (hC : 0 ≤ k)
    (hu : 0 ≤ U) (hn : 2 ≤ R.N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε)
    (count : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k U T) ≤ R.N^ε)
    {x y : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y}
    (hpath : Q.IsPath) (hsub : Q.toSubgraph ≤ H)
    (I : Fin A.n → Trip (R.commonTime S))
    (hI : totalTime I Q.support ≤ T)
    (Af : Fin A.n → Field (Fin A.n) R3)
    (cfg : ∀ v ∈ Q.support, Raw (R.diagKernel S k) (R.commonTime S) (cross H v) (Af v)) :
    (∃ Rf : Fin A.n → Op (R3 × R3),
      ∀ v ∈ Q.support, Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
    ∀ Rf : Fin A.n → Op (R3 × R3),
      (∀ v ∈ Q.support, Transfer (I v) (cross H v) (Af v) (Rf v)) →
      (ordered Rf Q.support).det = 1 ∧ ‖ordered Rf Q.support‖ ≤ R.N^(6*ε) := by
  have raw := fun v hv => (cfg v hv).coeff
  obtain ⟨L', hL', hb⟩ := R.diagKernel_limited S hk
  have bk : Limited (R.diagKernel S k) (R.commonTime S) := ⟨L', hL', hb⟩
  obtain ⟨Rf0, hRf0⟩ := exists_ordered bk raw I
  refine ⟨⟨Rf0, hRf0⟩, ?_⟩
  intro Rf hRf
  refine ⟨ordered_det hRf, ?_⟩
  exact R.path_concat_norm S wrd hk sR sS tR tS hz hA0 hcmp hcl hang hCd
    hdfR hdfS hexp hexpS hN hL hA Fm q hpath hsub
    (fun J tr => bagR J tr) (fun J tr => bagS J tr)
    fact hC hu hn he he1 ha hnε count I hI Af cfg Rf hRf

end
end NewtonI.Physical.Trial

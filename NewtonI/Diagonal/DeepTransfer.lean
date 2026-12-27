import NewtonI.Diagonal.Proposition
import NewtonI.Diagonal.DeepBags
import NewtonI.Diagonal.Cross

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 20000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
open NewtonI.Append
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {P : Ranks} {H : (Complete A.n).Subgraph}
variable {c B α ε k T Lmass A₀ U ν d₀ Cdagger : ℝ}

lemma nil_inside {i : Fin A.n} (hi : i ∈ H.verts) :
    (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).toSubgraph ≤ H := by
  constructor
  · intro v hv
    have : v = i := by
      simpa [Walk.support_nil] using (Walk.mem_verts_toSubgraph _).1 hv
    exact this ▸ hi
  · intro x y hxy
    have : s(x, y) ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).edges :=
      Walk.adj_toSubgraph_iff_mem_edges.1 hxy
    simp [Walk.edges_nil] at this

/-- Operator-norm bound for a deep nil transfer. -/
theorem deep_nil_norm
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
    (q : RangeData
      (⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩ :
        Rules (Fin A.n)) P.r)
    {i : Fin A.n} (hi : i ∈ H.verts)
    (bagR : ∀ (J : Family (Fin A.n)),
      Along (⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩) J
        (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i) →
      BagBound (⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩)
        J P.r R.N c ε α R.eventW)
    (bagS : ∀ (J : Family (Fin A.n)),
      Along (⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩) J
        (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i) →
      BagBound (⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩)
        J P.r R.N c ε α S.eventW)
    (fact : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T k Lmass R.N ε)
    (hC : 0 ≤ k)
    (hu : 0 ≤ U) (hn : 2 ≤ R.N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (count : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k U T) ≤ R.N^ε)
    (I : Fin A.n → Trip (R.commonTime S))
    (hI : totalTime I (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T)
    (Af : Fin A.n → Field (Fin A.n) R3)
    (cfg : ∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
      Raw (R.diagKernel S k) (R.commonTime S) (cross H v) (Af v))
    (Rf : Fin A.n → Op (R3 × R3))
    (hRf : ∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
      Transfer (I v) (cross H v) (Af v) (Rf v)) :
    ‖ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
      R.N^(6*ε) := by
  have hpath : (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).IsPath :=
    Walk.IsPath.nil
  have hsub := nil_inside (H := H) hi
  let r : Rules (Fin A.n) :=
    ⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩
  have qwalk := path_along (r := r) hpath hsub
  have raw := fun v hv => (cfg v hv).coeff
  obtain ⟨L', hL', hb⟩ := R.diagKernel_limited S hk
  have bk : Limited (R.diagKernel S k) (R.commonTime S) := ⟨L', hL', hb⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have fx : ‖x.1‖ ≤ 1 := (norm_fst_le x).trans hx.le
  have gx : ‖x.2‖ ≤ 1 := (norm_snd_le x).trans hx.le
  obtain ⟨run⟩ := chain_run hpath.support_nodup
    (fun y hy z hz => no_repeat (qwalk.old y hy) (qwalk.old z hz)) raw hRf x
  have bag := join_bags (fun e => (R.event_pos e).le) (fun e => (S.event_pos e).le)
    (bagR _ qwalk) (bagS _ qwalk)
  let τ := totalTime I (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support
  have env := R.path_regular_envelope (P := P) (H := H) (c := c) (U := U) S wrd
    hk sR sS tR tS hz hA0 hcmp hcl hCd hdfR hdfS hexp hexpS hang hN hpath hsub
    run.slot τ
  have hw : ∀ e, 0 ≤ R.joinedW S e := fun e => R.joinedW_nn S e
  have bill := elapsed_bound (ν := (0 : ℝ)) qwalk q env hw bag
    fact hC hL hA hu hI hn he he1 ha hnε (by norm_num) (by norm_num) count
    run.phase fx gx
    (transfer_bounded run.slot _ τ bk)
  have htime := bill τ ⟨run.pos, le_rfl⟩
  rw [run.finish.1, run.finish.2] at htime
  have hpow : R.N ^ (6 * ε + 3 * (0 : ℝ)) = R.N ^ (6 * ε) := by ring_nf
  rw [hpow] at htime
  let Uop := ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support
  have htime' : 2 * (‖(Uop x).1‖ + ‖(Uop x).2‖) ≤ R.N^(6*ε) := htime
  rw [Prod.norm_def]
  have h1 : ‖(Uop x).1‖ ≤ R.N^(6*ε) := by
    linarith [norm_nonneg (Uop x).1, norm_nonneg (Uop x).2]
  have h2 : ‖(Uop x).2‖ ≤ R.N^(6*ε) := by
    linarith [norm_nonneg (Uop x).1, norm_nonneg (Uop x).2]
  exact _root_.max_le h1 h2

/-- A single deep diagonal transfer is the length-zero path of `p:diag`. -/
theorem deep_transfer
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
    (q : RangeData
      (⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩ :
        Rules (Fin A.n)) P.r)
    {i : Fin A.n} (hi : i ∈ H.verts)
    (bagR : ∀ (J : Family (Fin A.n)),
      Along (⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩) J
        (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i) →
      BagBound (⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩)
        J P.r R.N c ε α R.eventW)
    (bagS : ∀ (J : Family (Fin A.n)),
      Along (⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩) J
        (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i) →
      BagBound (⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩)
        J P.r R.N c ε α S.eventW)
    (fact : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T k Lmass R.N ε)
    (hC : 0 ≤ k)
    (hu : 0 ≤ U) (hn : 2 ≤ R.N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (count : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k U T) ≤ R.N^ε)
    (_ht : R.commonTime S ≤ T)
    (I : Fin A.n → Trip (R.commonTime S))
    (hI : totalTime I (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T)
    (Af : Fin A.n → Field (Fin A.n) R3)
    (cfg : ∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
      Raw (R.diagKernel S k) (R.commonTime S) (cross H v) (Af v)) :
    ∃ Rf : Fin A.n → Op (R3 × R3),
      (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
        Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
      ∀ Rf : Fin A.n → Op (R3 × R3),
        (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
          Transfer (I v) (cross H v) (Af v) (Rf v)) →
        (ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support).det = 1 ∧
        ‖ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
          R.N^(6*ε) := by
  have hpath : (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).IsPath :=
    Walk.IsPath.nil
  have hsub := nil_inside (H := H) hi
  have raw := fun v hv => (cfg v hv).coeff
  obtain ⟨L', hL', hb⟩ := R.diagKernel_limited S hk
  have bk : Limited (R.diagKernel S k) (R.commonTime S) := ⟨L', hL', hb⟩
  obtain ⟨Rf0, hRf0⟩ := exists_ordered bk raw I
  refine ⟨Rf0, hRf0, ?_⟩
  intro Rf hRf
  refine ⟨ordered_det hRf, ?_⟩
  exact R.deep_nil_norm S wrd hk sR sS tR tS hz hA0 hcmp hcl hang hCd
    hdfR hdfS hexp hexpS hN hL hA q hi
    bagR bagS fact hC hu hn he he1 ha hnε hν hν1 count I hI Af cfg Rf hRf

end
end NewtonI.Physical.Trial

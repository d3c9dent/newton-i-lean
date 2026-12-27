import NewtonI.Diagonal.SplitFibre
import NewtonI.Diagonal.SelectedPath
import NewtonI.Diagonal.Binary
import NewtonI.Diagonal.Bags
import CoulombR3.Section3.DiagonalJoint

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
open NewtonI.Diagonal NewtonI.Words Cover Series
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {P : Ranks} {H : (Complete A.n).Subgraph}
variable {c B α ε k T Lmass A₀ U ν d₀ Cdagger ξ : ℝ}

/-- Combined two-centre fee of a non-tiny joint edge. Independent of `N`. -/
def jointFee (k : ℝ) := Focus.base k * (((2 : ℝ) ^ Focus.power k) ^ 2 * A.b)

lemma jointFee_nn (_hk : 0 ≤ k) : 0 ≤ jointFee (A := A) k := by
  have := Focus.base_pos k
  have := A.bp
  unfold jointFee
  positivity

/-- `insert` using the classical decidable equality of the Coulomb diagonal files. -/
abbrev jointInsert (e : PairId A.n) (J : Finset (PairId A.n)) :=
  @insert (PairId A.n) (Finset (PairId A.n))
    (@Finset.instInsert _ fun a b => Classical.propDecidable (a = b)) e J

def markedJoint (ν : ℝ) (e : PairId A.n) :=
  ¬ e.IsDiag ∧ R.G.Q (R.label e) ≤ R.N^(-(1/3:ℝ)+ν) ∧
    S.G.Q (S.label e) ≤ S.N^(-(1/3:ℝ)+ν)

lemma joint_coeff_insert
    {k : Kernel (Fin A.n)} {s : ℝ}
    {Af Bf : Field (Fin A.n) R3} {i j : Fin A.n}
    (p : Raw k s (jointInsert s(i, j) (cross H i)) Af)
    (q : Raw k s (jointInsert s(j, i) (cross H j)) Bf) :
    Coeff k s (jointSet H i j) (jointField H i j Af Bf) := by
  have hp : Raw k s
      (@insert (PairId A.n) (Finset (PairId A.n))
        (@Finset.instInsert _ fun a b => Classical.propDecidable (a = b))
        s(i, j) (cross H i)) Af := fun e he =>
    p e (by simpa [jointInsert, Finset.mem_insert] using he)
  have hq : Raw k s
      (@insert (PairId A.n) (Finset (PairId A.n))
        (@Finset.instInsert _ fun a b => Classical.propDecidable (a = b))
        s(j, i) (cross H j)) Bf := fun e he =>
    q e (by simpa [jointInsert, Finset.mem_insert] using he)
  apply joint_coeff
  · convert hp
  · convert hq

lemma fuse_of_joint {ν : ℝ} (hν : ν ≤ R.L.nu) (hνS : ν ≤ S.L.nu)
    {e : PairId A.n} (h : R.markedJoint S ν e) :
    R.G.fuse R.L (R.label e) ∧ S.G.fuse S.L (S.label e) := by
  constructor
  · change R.G.Q (R.label e) ≤ R.N^(-(1/3:ℝ)+R.L.nu)
    exact h.2.1.trans (Real.rpow_le_rpow_of_exponent_le R.one (by linarith))
  · change S.G.Q (S.label e) ≤ S.N^(-(1/3:ℝ)+S.L.nu)
    exact h.2.2.trans (Real.rpow_le_rpow_of_exponent_le S.one (by linarith))

/-- Local compatibility of a joint edge: either both copies are non-tiny,
or the two histories share a binary chart. Mixed tiny status is excluded. -/
def JointCompatible (e : PairId A.n) : Prop :=
  (R.nonTiny e ∧ S.nonTiny e) ∨ R.SameCell S (R.label e)

lemma jointCompatible_of_nontiny {e : PairId A.n}
    (hb : R.nonTiny e) (hb' : S.nonTiny e) : R.JointCompatible S e :=
  Or.inl ⟨hb, hb'⟩

lemma jointCompatible_of_sameCell {e : PairId A.n}
    (h : R.SameCell S (R.label e)) : R.JointCompatible S e :=
  Or.inr h

/-- Non-tiny joint passage on the elapsed-time axis, with the two-centre
charge paid once. -/
theorem joint_passage_norm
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
    {i j : Fin A.n} (hadj : H.Adj i j)
    (hjnt : R.markedJoint S ν s(i,j))
    (hb : R.nonTiny s(i,j)) (hb' : S.nonTiny s(i,j))
    (hνR : ν ≤ R.L.nu) (hνS : ν ≤ S.L.nu)
    (bagR : ∀ (J : Family (Fin A.n)),
      Along (rulesOf (R := R) (H := H) (P := P) Fm c) J
        (.cons (H.adj_sub hadj) .nil) →
      RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
        J P.r P.g R.N c ε α R.eventW)
    (bagS : ∀ (J : Family (Fin A.n)),
      Along (rulesOf (R := R) (H := H) (P := P) Fm c) J
        (.cons (H.adj_sub hadj) .nil) →
      RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fm c)
        J P.r P.g R.N c ε α S.eventW)
    (fact : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T (2 * k) Lmass R.N ε)
    (hC : 0 ≤ 2 * k)
    (hu : 0 ≤ U) (hn : 2 ≤ R.N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hU : jointFee (A := A) k * (k * 4 * (R.N^(3*ν) * R.K^3 + S.N^(3*ν) * S.K^3)) ≤
      U * R.N^(3*ν))
    (count : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) U T) ≤ R.N^ε)
    (I : Trip (R.commonTime S)) (ht : I.duration ≤ T)
    (Af Bf : Field (Fin A.n) R3)
    (cfg : Raw (R.diagKernel S k) (R.commonTime S) (jointInsert s(i,j) (cross H i)) Af)
    (cfg' : Raw (R.diagKernel S k) (R.commonTime S) (jointInsert s(j,i) (cross H j)) Bf)
    (Rf : Op ((R3 × R3) × R3 × R3))
    (hRf : Transfer I (jointSet H i j) (jointField H i j Af Bf) Rf) :
    ‖Rf‖ ≤ R.N^(6*ε+3*ν) := by
  let r : Rules (Fin A.n) :=
    rulesOf (R := R) (H := H) (P := P) Fm c
  have tr := joint_along (r := r) hadj
  have l := joint_coeff_insert (H := H) cfg cfg'
  obtain ⟨L', hL', hbnd⟩ := R.diagKernel_limited S hk
  have bk : Limited (R.diagKernel S k) (R.commonTime S) := ⟨L', hL', hbnd⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have fx : ‖x.1‖ ≤ 1 := (norm_fst_le x).trans hx.le
  have gx : ‖x.2‖ ≤ 1 := (norm_snd_le x).trans hx.le
  let run := hRf.run l x
  have bag := join_restricted (P := P) (c := c) (ε := ε) (α := α)
    (fun e => (R.event_pos e).le) (fun e => (S.event_pos e).le)
    (bagR _ tr) (bagS _ tr)
  let τ := I.duration
  let kp := pulled run.slot (R.diagKernel S k)
  let Cp := R.pullCenters S run.slot
  have mkp : ∀ e, Measurable (kp e) := fun e =>
    ((run.slot e).bound (R.diagKernel S k e) (R.diagKernel_meas S k e) 0 τ).1
  have finite : ∀ e ∈ jointSet H i j, Words.moment kp Cp τ e ≠ ⊤ :=
    fun e _ => R.pull_finite S run.slot hk e τ
  have hext : ∀ e ∈ jointSet H i j, e ∉ edges r.H →
      Words.surcharge kp Cp τ 1 ∅ e ≤ ENNReal.ofReal (Real.exp (4 * (2 * k))) := by
    intro e he hout
    have hout' : e ∈ Diagonal.outer r (jointSet H i j) := by
      simpa [Diagonal.outer] using And.intro he hout
    have hreg := R.crossing_regular S wrd hcl hang (rfl : r.H = H) tr hout'
    have hd : ¬ e.IsDiag :=
      (⊤ : SimpleGraph (Fin A.n)).not_isDiag_of_mem_edgeSet (tr.proper _ he)
    have hs := R.surcharge_regular S hk hd hreg
    have hp := R.surcharge_pull S run.slot hk e τ
    refine hp.trans (hs.trans ?_)
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  have hmass : ∀ e ∈ jointSet H i j, e ∉ edges r.H →
      (∫⁻ t in Icc 0 τ, kp e t) ≤
        ENNReal.ofReal ((2 * (Lmass * A₀ * Real.log R.N)) * R.joinedW S e) := by
    intro e he hout
    have hout' : e ∈ Diagonal.outer r (jointSet H i j) := by
      simpa [Diagonal.outer] using And.intro he hout
    have hm := R.mass_outer S sR sS tR tS hz hk hA0 hcmp hcl hCd
      hdfR hdfS hexp hexpS hN (rfl : r.H = H) tr hout'
    exact (R.pull_mass S run.slot e τ).trans hm
  have hjoint : ∀ e ∈ jointSet H i j, e ∈ edges r.H →
      Words.surcharge kp Cp τ 1 ∅ e * (∫⁻ t in Icc 0 τ, kp e t) ≤
        ENNReal.ofReal (U * R.N^(3*ν)) := by
    intro e he hin
    have heq : e = s(i,j) := joint_inner he hin
    subst e
    have hd : ¬ s(i,j).IsDiag := hjnt.1
    have hf := R.fuse_of_joint S hνR hνS hjnt
    have hsurch := (R.surcharge_pull S run.slot hk s(i,j) τ).trans
      (R.surcharge_one_fee S wrd hd hb hb')
    have hmassJ := (R.pull_mass S run.slot s(i,j) τ).trans
      (R.joint_mass S sR sS hk hd hf.1 hf.2 hjnt.2.1 hjnt.2.2)
    refine (mul_le_mul' hsurch hmassJ).trans ?_
    have hfee : 0 ≤ Focus.base k * ((2 ^ Focus.power k) ^ 2 * A.b) := by
      simpa [jointFee] using jointFee_nn (A := A) hk
    rw [← ENNReal.ofReal_mul hfee]
    exact ENNReal.ofReal_le_ofReal (by simpa [jointFee] using hU)
  have hw : ∀ e, 0 ≤ R.joinedW S e := fun e => R.joinedW_nn S e
  have hk1 : 1 ≤ r.K :=
    Nat.le_trans (by decide : (1 : ℕ) ≤ 10) (by simpa [r, rulesOf] using P.hk)
  have hg : r.g = firstRank (K := r.K) hk1 r.δ (-30) := by
    simp [r, rulesOf, Ranks.g]
  have bill := elapsed_bound_split_common (Cext := 2 * k) (L := Lmass) (A := A₀) (U := U)
    (ν := ν) tr q hg rfl mkp Cp hw bag fact hC hL hA hu ht hn he he1 ha hnε hν hν1 count
    finite hext hmass hjoint run.phase fx gx
    (transfer_bounded run.slot _ τ bk)
  have htime := bill τ ⟨run.pos, le_rfl⟩
  rw [run.finish.1, run.finish.2] at htime
  rw [Prod.norm_def]
  refine _root_.max_le ?_ ?_
  · have hx1 : ‖(Rf x).1‖ ≤ 2 * (‖(Rf x).1‖ + ‖(Rf x).2‖) := by
      linarith [norm_nonneg (Rf x).1, norm_nonneg (Rf x).2]
    exact hx1.trans htime
  · have hx2 : ‖(Rf x).2‖ ≤ 2 * (‖(Rf x).1‖ + ‖(Rf x).2‖) := by
      linarith [norm_nonneg (Rf x).1, norm_nonneg (Rf x).2]
    exact hx2.trans htime

theorem joint_passage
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
    {i j : Fin A.n} (hadj : H.Adj i j)
    (hjnt : R.markedJoint S ν s(i,j))
    (hb : R.nonTiny s(i,j)) (hb' : S.nonTiny s(i,j))
    (hνR : ν ≤ R.L.nu) (hνS : ν ≤ S.L.nu)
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
    (hU : jointFee (A := A) k * (k * 4 * (R.N^(3*ν) * R.K^3 + S.N^(3*ν) * S.K^3)) ≤
      U * R.N^(3*ν))
    (count : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) U T) ≤ R.N^ε)
    (I : Trip (R.commonTime S)) (ht : I.duration ≤ T)
    (Af Bf : Field (Fin A.n) R3)
    (cfg : Raw (R.diagKernel S k) (R.commonTime S) (jointInsert s(i,j) (cross H i)) Af)
    (cfg' : Raw (R.diagKernel S k) (R.commonTime S) (jointInsert s(j,i) (cross H j)) Bf) :
    (∃! Rf, Transfer I (jointSet H i j) (jointField H i j Af Bf) Rf) ∧
      ∀ Rf : Op ((R3 × R3) × R3 × R3),
        Transfer I (jointSet H i j) (jointField H i j Af Bf) Rf →
        Rf.det = 1 ∧ ‖Rf‖ ≤ R.N^(6*ε+3*ν) := by
  obtain ⟨L', hL', hbnd⟩ := R.diagKernel_limited S hk
  have bk : Limited (R.diagKernel S k) (R.commonTime S) := ⟨L', hL', hbnd⟩
  have l := joint_coeff_insert (H := H) cfg cfg'
  refine ⟨transfer_exists_unique l bk I, fun Rf hRf => ⟨hRf.det, ?_⟩⟩
  exact R.joint_passage_norm S wrd hk sR sS tR tS hz hA0 hcmp hcl hang hCd
    hdfR hdfS hexp hexpS hN hL hA Fm q hadj hjnt hb hb' hνR hνS
    (fun J tr => bagR J tr) (fun J tr => bagS J tr)
    fact hC hu hn he he1 ha hnε hν hν1 hU count I ht Af Bf cfg cfg' Rf hRf

/-- Exterior arms of a joint binary: neighbours of `i` outside the measured set. -/
def exteriorArms (H : (Complete A.n).Subgraph) (i j : Fin A.n) :
    Finset (Outside i j) :=
  Finset.univ.filter fun x => x.val ∉ H.verts

/-- Joint binary transfer, from `l:dressed` on a common chart. -/
theorem joint_binary_dressed
    (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    {e : Edge A.n} (h : R.SameCell S e) (hn : Allowance R.N c ξ)
    (hp : A.b ^ diagPower A ≤ R.N ^ (ξ / 8))
    (J : Finset (Outside e.l e.r)) (K : Finset (Outside e.r e.l))
    {s t : ℝ} (hs : s ∈ R.commonSet S) (ht : t ∈ R.commonSet S) :
    ‖(R.pairSystem S e J K).transfer t s‖ ≤ R.N^(6*ξ) ∧
      ‖(R.pairSystem S e J K).response t s‖ ≤ R.N^(6*ξ) * |t-s| :=
  R.joint_binary_bound S a b h hn hp J K hs ht

end
end NewtonI.Physical.Trial

import NewtonI.Diagonal.LocalEnvelope
import NewtonI.Diagonal.Moments
import NewtonI.Diagonal.Uniform
import NewtonI.Selection.Boundary
import NewtonI.Selection.Physical
import NewtonI.Append.Pairs
import NewtonI.Outside.Deep
import NewtonI.Physical.Uniform

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
set_option maxRecDepth 3600
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k Cdagger d ε : ℝ} {l : PairId A.n}
variable {P : Ranks} {H : (Complete A.n).Subgraph} {c B α δtree : ℝ}

/-- Crossing edges between the measured set and its complement are
non-tiny and light in both histories. -/
def CrossLight (H : (Complete A.n).Subgraph) (ε : ℝ) : Prop :=
  ∀ i j, i ∈ H.verts → j ∉ H.verts →
    ¬ R.P.tiny (R.label s(i,j)) ∧ ¬ S.P.tiny (S.label s(i,j)) ∧
      R.eventW s(i,j) ≤ R.N^(2*ε) ∧ S.eventW s(i,j) ≤ S.N^(2*ε)

lemma repeatLimit_le_one : R.repeatLimit ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos R.one (by linarith [R.L.chi_pos])

lemma not_tiny_of_small_weight (hb : R.eventW l ≤ R.N^(2*ε))
    (hbin : 2*ε < 1/3 - 5*R.L.nu) : ¬ R.P.tiny (R.label l) := by
  intro ht
  have : R.N^(1/3 - 5*R.L.nu) ≤ R.N^(2*ε) := (R.binary_start ht).trans hb
  exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one hbin).not_ge this

lemma angle_weight_lower (s : R.Stopped) {e : Edge A.n}
    (ha : R.G.angle R.L e) :
    R.N^(1/3 - 3*R.L.chi) ≤ R.G.w e := by
  have hQ := R.G.Q_lower e
  have hlow := R.G.angle_lower R.L (R.sizes s) ha
  have hQ2 : R.N^(-(2/3:ℝ)) ≤ R.G.Q e ^ 2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg R.nn.le _) hQ 2
    have heq : (R.N ^ (-(1/3:ℝ))) ^ 2 = R.N ^ (-(2/3:ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul R.nn.le]
      congr 1
      ring
    rwa [heq] at h
  have hmul : R.N^(1-3*R.L.chi) * R.N^(-(2/3:ℝ)) ≤ R.G.w e :=
    (mul_le_mul_of_nonneg_left hQ2 (Real.rpow_nonneg R.nn.le _)).trans hlow
  have heq : R.N^(1-3*R.L.chi) * R.N^(-(2/3:ℝ)) = R.N^(1/3 - 3*R.L.chi) := by
    rw [← Real.rpow_add R.nn]
    congr 1
    ring
  rwa [heq] at hmul

/-- A light non-tiny edge is regular: nonregular edges have angle and
therefore weight at least `N^{1/3-3χ}`. -/
lemma regular_of_light
    (wrd : R.WordData S k Cdagger d)
    (hb : ¬ R.P.tiny (R.label l)) (hb' : ¬ S.P.tiny (S.label l))
    (hw : R.eventW l ≤ R.N^(2*ε))
    (hang : 2*ε < 1/3 - 3*R.L.chi) :
    l ∈ R.regularSet S := by
  by_contra hr
  have u := R.exception S wrd.left wrd.right wrd.rl wrd.rr wrd.same hb hb' hr
  have ha : R.G.angle R.L (R.label l) := ⟨u.1.1, u.2.2.1⟩
  have hlow := R.angle_weight_lower wrd.left ha
  have : R.N^(1/3 - 3*R.L.chi) ≤ R.N^(2*ε) := hlow.trans hw
  exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one hang).not_ge this

lemma moment_regular (hk : 0 ≤ k) {l : PairId A.n} (hd : ¬ l.IsDiag)
    (hr : l ∈ R.regularSet S) :
    edgeMoment (R.diagKernel S k) (R.τ₀ S) (R.commonTime S) l ≤
      ENNReal.ofReal k := by
  rw [R.moment_word S hk hd]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm : R.m₀ S l ≤ 1 := hr.1.trans R.repeatLimit_le_one
  exact mul_le_of_le_one_right hk hm

lemma crossing_regular
    (wrd : R.WordData S k Cdagger d)
    (hcl : R.CrossLight S H ε)
    (hang : 2*ε < 1/3 - 3*R.L.chi)
    {r : Rules (Fin A.n)} (hrH : r.H = H)
    {J : Family (Fin A.n)} {a b : Fin A.n}
    {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (tr : Along r J Q) {e : PairId A.n} (he : e ∈ outer r J) :
    e ∈ R.regularSet S := by
  induction e using Sym2.ind with
  | _ v w =>
    have hcross := tr.crossing v w he
    have hne : v ≠ w := by
      intro eq
      subst w
      rcases hcross with p|p
      · exact p.2 (tr.old v p.1)
      · exact p.2 (tr.old v p.1)
    rcases hcross with ⟨hv, hw⟩|⟨hw, hv⟩
    · have hi : v ∈ H.verts := hrH ▸ tr.old v hv
      have hj : w ∉ H.verts := hrH ▸ hw
      obtain ⟨hb, hb', hwt, _⟩ := hcl v w hi hj
      exact R.regular_of_light S wrd hb hb' hwt hang
    · have hi : w ∈ H.verts := hrH ▸ tr.old w hw
      have hj : v ∉ H.verts := hrH ▸ hv
      obtain ⟨hb, hb', hwt, _⟩ := hcl w v hi hj
      have hreg := R.regular_of_light S wrd hb hb' hwt hang
      simpa [Sym2.eq_swap] using hreg

lemma mass_joined_local
    (sR : R.Stopped) (sS : S.Stopped) (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀) (hk : 0 ≤ k)
    {Lmass A₀ : ℝ} (hA0 : A₀ = R.P.a.A₀)
    (hcmp : k * (R.secantC S * (1+Cdagger)) ≤ 2 * Lmass)
    (hb : ¬ R.P.tiny (R.label l)) (hb' : ¬ S.P.tiny (S.label l))
    (hw : R.eventW l ≤ R.N^(2*ε)) (hv : S.eventW l ≤ S.N^(2*ε))
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexpS : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hN : R.N = S.N)
    (hd : ¬ l.IsDiag) :
    (∫⁻ t in Icc (0:ℝ) (R.commonTime S), R.diagKernel S k l t) ≤
      ENNReal.ofReal (2 * (Lmass * A₀ * Real.log R.N) * R.joinedW S l) := by
  have h := R.diag_mass S (ε := ε) sR sS tR tS hz hk l hd hb hb' hw hv
    hCd hdfR hdfS hexp hexpS hN
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hwj : 0 ≤ R.joinedW S l := R.joinedW_nn S l
  have hZ : R.Z = A₀ * Real.log R.N := by simp [Z, hA0]
  have hlog : 0 ≤ Real.log R.N := Real.log_nonneg R.one
  have hA0nn : 0 ≤ A₀ := by rw [hA0]; exact R.P.a.cost.le
  have hcost : k * (R.secantC S * (1 + Cdagger) * R.Z) ≤
      2 * (Lmass * A₀ * Real.log R.N) := by
    rw [hZ]
    have := mul_le_mul_of_nonneg_right hcmp (mul_nonneg hA0nn hlog)
    convert this using 1 <;> ring
  have := mul_le_mul_of_nonneg_right hcost hwj
  simpa [joinedW, mul_assoc, mul_left_comm, mul_comm] using this

lemma mass_outer
    (sR : R.Stopped) (sS : S.Stopped) (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀) (hk : 0 ≤ k)
    {Lmass A₀ : ℝ} (hA0 : A₀ = R.P.a.A₀)
    (hcmp : k * (R.secantC S * (1+Cdagger)) ≤ 2 * Lmass)
    (hcl : R.CrossLight S H ε)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexpS : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hN : R.N = S.N)
    {r : Rules (Fin A.n)} (hrH : r.H = H)
    {J : Family (Fin A.n)} {a b : Fin A.n}
    {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (tr : Along r J Q) {e : PairId A.n} (he : e ∈ outer r J) :
    (∫⁻ t in Icc (0:ℝ) (R.commonTime S), R.diagKernel S k e t) ≤
      ENNReal.ofReal (2 * (Lmass * A₀ * Real.log R.N) * R.joinedW S e) := by
  induction e using Sym2.ind with
  | _ v w =>
    have hcross := tr.crossing v w he
    have hd : ¬ s(v,w).IsDiag := by
      intro hdiag
      have : v = w := Sym2.mk_isDiag_iff.mp hdiag
      subst w
      rcases hcross with p|p <;> exact p.2 (tr.old v p.1)
    rcases hcross with ⟨hv, hw⟩|⟨hw, hv⟩
    · have hi : v ∈ H.verts := hrH ▸ tr.old v hv
      have hj : w ∉ H.verts := hrH ▸ hw
      obtain ⟨hb, hb', hwt, hwt'⟩ := hcl v w hi hj
      exact R.mass_joined_local S sR sS tR tS hz hk hA0 hcmp hb hb' hwt hwt'
        hCd hdfR hdfS hexp hexpS hN hd
    · have hi : w ∈ H.verts := hrH ▸ tr.old w hw
      have hj : v ∉ H.verts := hrH ▸ hv
      obtain ⟨hb, hb', hwt, hwt'⟩ := hcl w v hi hj
      have hd' : ¬ s(w,v).IsDiag := by simpa [Sym2.eq_swap] using hd
      have hmass := R.mass_joined_local S sR sS tR tS hz hk hA0 hcmp hb hb' hwt hwt'
        hCd hdfR hdfS hexp hexpS hN hd'
      simpa [Sym2.eq_swap] using hmass

lemma crossLight_of_weights
    (hbinR : 2*ε < 1/3 - 5*R.L.nu) (hbinS : 2*ε < 1/3 - 5*S.L.nu)
    (hwR : ∀ i j, i ∈ H.verts → j ∉ H.verts → R.eventW s(i,j) ≤ R.N^(2*ε))
    (hwS : ∀ i j, i ∈ H.verts → j ∉ H.verts → S.eventW s(i,j) ≤ S.N^(2*ε)) :
    R.CrossLight S H ε := by
  intro i j hi hj
  have hne : i ≠ j := fun eq => hj (eq ▸ hi)
  refine ⟨R.not_tiny_of_small_weight (hwR i j hi hj) hbinR,
    S.not_tiny_of_small_weight (hwS i j hi hj) hbinS,
    hwR i j hi hj, hwS i j hi hj⟩

lemma touching_cross {i j : Fin A.n} (hi : i ∈ H.verts) (hj : j ∉ H.verts) :
    touching29 H s(i,j) ∧ ¬ (∀ x ∈ s(i,j), x ∈ H.verts) := by
  have hne : i ≠ j := fun eq => hj (eq ▸ hi)
  refine ⟨⟨?_, i, j, rfl, hi, ?_⟩, ?_⟩
  · intro hm
    exact hj (H.edge_vert (Subgraph.mem_edgeSet.mp hm).symm)
  · exact (SimpleGraph.top_adj _ _).2 hne
  · intro hall
    exact hj (hall j (by simp))

lemma cross_weight_of_boundary (Hch : Chart A) (hsub : Hch.1.sub = H)
    (hB : R.Boundary P c B α ε Hch)
    {i j : Fin A.n} (hi : i ∈ H.verts) (hj : j ∉ H.verts) :
    R.eventW s(i,j) ≤ R.N^(2*ε) := by
  have ht := touching_cross (H := H) hi hj
  have ht' : touching29 Hch.1.sub s(i,j) := by simpa [hsub] using ht.1
  have hout : ¬ (∀ x ∈ s(i,j), x ∈ Hch.1.sub.verts) := by simpa [hsub] using ht.2
  exact (hB.2 s(i,j) ht').2 hout

lemma crossLight_of_boundary
    (HR : Chart A) (HS : Chart A) (hR : HR.1.sub = H) (hS : HS.1.sub = H)
    (hBR : R.Boundary P c B α ε HR) (hBS : S.Boundary P c B α ε HS)
    (hbinR : 2*ε < 1/3 - 5*R.L.nu) (hbinS : 2*ε < 1/3 - 5*S.L.nu) :
    R.CrossLight S H ε :=
  R.crossLight_of_weights S hbinR hbinS
    (fun i j hi hj => R.cross_weight_of_boundary (P := P) (c := c) (B := B) (α := α)
      HR hR hBR hi hj)
    (fun i j hi hj => S.cross_weight_of_boundary (P := P) (c := c) (B := B) (α := α)
      HS hS hBS hi hj)

lemma crossLight_of_deep
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hcR : R.q.c ≤ 1/10) (hcS : S.q.c ≤ 1/10)
    (hdR : R.DeepSet H) (hdS : S.DeepSet H)
    (hεR : 4 * R.q.c ≤ ε) (hεS : 4 * S.q.c ≤ ε)
    (htreeR : R.smallTrees 2 δtree) (htreeS : S.smallTrees 2 δtree)
    (hδ : δtree ≤ 3 * ε / 2)
    (hboostR : boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c))
    (hboostS : boostC A * Real.log S.N ≤ S.N^(ε / 2 - 2 * S.q.c))
    (hbinR : 2*ε < 1/3 - 5*R.L.nu) (hbinS : 2*ε < 1/3 - 5*S.L.nu) :
    R.CrossLight S H ε := by
  intro i j hi hj
  have hwR := R.deep_cross_weight sR tR hcR hεR htreeR hδ hboostR hdR hi hj
  have hwS := S.deep_cross_weight sS tS hcS hεS htreeS hδ hboostS hdS hi hj
  exact ⟨R.not_tiny_of_small_weight hwR hbinR,
    S.not_tiny_of_small_weight hwS hbinS, hwR, hwS⟩

lemma path_crossing {i j v w : Fin A.n}
    {Q : (⊤ : SimpleGraph (Fin A.n)).Walk i j}
    (he : s(v,w) ∈ edgeList (cross H) Q.support) :
    (v ∈ Q.support ∧ w ∉ H.verts) ∨ (w ∈ Q.support ∧ v ∉ H.verts) := by
  obtain ⟨z, hz, h⟩ := mem_list.mp he
  obtain ⟨u, hu, eq⟩ := mem_cross.mp h
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨hz, hu⟩
  · exact .inr ⟨hz, hu⟩

lemma path_regular_envelope
    (wrd : R.WordData S k Cdagger d)
    (hk : 0 ≤ k)
    (sR : R.Stopped) (sS : S.Stopped) (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    {Lmass A₀ U : ℝ} (hA0 : A₀ = R.P.a.A₀)
    (hcmp : k * (R.secantC S * (1+Cdagger)) ≤ 2 * Lmass)
    (hcl : R.CrossLight S H ε)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2*ε + R.L.chi + 2*R.q.c ≤ 1)
    (hexpS : 2*ε + S.L.chi + 2*S.q.c ≤ 1)
    (hang : 2*ε < 1/3 - 3*R.L.chi)
    (hN : R.N = S.N)
    {i j : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk i j}
    (hpath : Q.IsPath) (hsub : Q.toSubgraph ≤ H)
    (u : PairId A.n → Slot (R.commonTime S)) (τ : ℝ) :
    let r : Rules (Fin A.n) :=
      ⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩
    Envelope r (edgeList (cross H) Q.support)
      (pulled u (R.diagKernel S k)) τ k
      (2 * (Lmass * A₀ * Real.log R.N)) (U * R.N^(3*(0:ℝ)))
      (R.joinedW S) := by
  intro r
  have tr := path_along (r := r) hpath hsub
  refine transfer_envelope_regular (C := k) tr u τ
    (R.diagKernel_meas S k) (R.τ₀ S) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ v w =>
      have hcross := path_crossing (H := H) he
      have hd : ¬ s(v,w).IsDiag :=
        (⊤ : SimpleGraph (Fin A.n)).not_isDiag_of_mem_edgeSet (tr.proper _ he)
      rcases hcross with ⟨hv, hw⟩|⟨hw, hv⟩
      · obtain ⟨hb, hb', hwt, _⟩ := hcl v w (tr.old v hv) hw
        exact R.moment_regular S hk hd
          (R.regular_of_light S wrd hb hb' hwt hang)
      · obtain ⟨hb, hb', hwt, _⟩ := hcl w v (tr.old w hw) hv
        have hreg := R.regular_of_light S wrd hb hb' hwt hang
        have hmem : s(v,w) ∈ R.regularSet S := by simpa [Sym2.eq_swap] using hreg
        exact R.moment_regular S hk hd hmem
  · intro e he _hout
    induction e using Sym2.ind with
    | _ v w =>
      have hcross := path_crossing (H := H) he
      have hd : ¬ s(v,w).IsDiag :=
        (⊤ : SimpleGraph (Fin A.n)).not_isDiag_of_mem_edgeSet (tr.proper _ he)
      rcases hcross with ⟨hv, hw⟩|⟨hw, hv⟩
      · obtain ⟨hb, hb', hwt, hwt'⟩ := hcl v w (tr.old v hv) hw
        exact R.mass_joined_local S sR sS tR tS hz hk hA0 hcmp hb hb' hwt hwt'
          hCd hdfR hdfS hexp hexpS hN hd
      · obtain ⟨hb, hb', hwt, hwt'⟩ := hcl w v (tr.old w hw) hv
        have hd' : ¬ s(w,v).IsDiag := by simpa [Sym2.eq_swap] using hd
        have hmass := R.mass_joined_local S sR sS tR tS hz hk hA0 hcmp hb hb' hwt hwt'
          hCd hdfR hdfS hexp hexpS hN hd'
        simpa [Sym2.eq_swap] using hmass
  · intro e heJ hH
    obtain ⟨v, _, m⟩ := mem_list.mp heJ
    exact (cross_out (H := H) m hH).elim

end
end NewtonI.Physical.Trial



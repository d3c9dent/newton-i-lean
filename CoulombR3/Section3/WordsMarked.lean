import CoulombR3.Section3.WordsMoment
open MeasureTheory Set Filter
namespace CoulombR3.Section3
open Section1 Section2 Section2.Repeat
def Bright {N : ℕ} (B : ExtendedBackground) (p : LocalTestParams) (A : ℝ)
    {P : GroupSystem N} (e : LocalEdge P) :=
  P.N^(1/3-3*p.chi) ≤ (e.omega B.T B.Tbar A).real univ ∧
  (∃ ε : ℝ, 0 < ε ∧ e.IsolatedAtSpeed B.toVlasovBackground ε) ∧
  ∃ F : PulseProfile P e.left e.right, P.N^(-p.chi) ≤ pulseTheta P.N F.p F.Q

def MarkedReady (B : ExtendedBackground) (A₀ : ℝ) (params : LocalTestParams) (c L : ℝ) {N : ℕ} (P : GroupSystem N) : Prop :=
  P.N = N ∧ P.t₀ = 0 ∧ P.t₁ ≤ 1 ∧ ∃ M : Set (LocalEdge P), IsMatching LocalEdge.Adj M ∧
    (∀ e ∈ M, Bright B params A₀ e) ∧
    ∀ e : LocalEdge P, ∀ s ≤ P.t₁,
      (∃ F : Peak P.N s c L (radius e), P.N ^ (-params.chi) ≤ F.θ → e ∈ M) ∨
      Diffuse P.N s (z params P.N) (b P.N) (radius e)

set_option maxHeartbeats 5000000 in
theorem prepare_marked (B : ExtendedBackground) (params : LocalTestParams) {β γ Cstar Cprobe : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hCstar : 0 < Cstar) (hCprobe : 0 < Cprobe) :
    ∃ c L : ℝ, 0 < c ∧ 1 ≤ L ∧ ∀ A₀ : ℝ, 0 < A₀ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ P : GroupSystem N, Prefix B params β γ Cstar A₀ Cprobe P → MarkedReady B A₀ params c L P := by
  classical
  obtain ⟨ε, c, C, Cq, Θ, hε, hc, hC, hCq, hΘ, hprofile⟩ := localProfiles_of_bulk B β
  let L := max 1 (max Θ (2/c^2))
  refine ⟨c,L,hc,le_max_left ..,?_⟩
  intro A₀ hA₀
  have htr := bulkTraceConst_pos B.toVlasovBackground β
  obtain ⟨Nsc,hsc⟩ := eventually_atTop.mp (scales params hA₀ htr)
  obtain ⟨C₁, _, hC₁, _, Nb, hbulk⟩ :=
    proposition_bulk_proof B.toVlasovBackground β γ hβ hβγ hγ Cstar hCstar A₀ hA₀ Cprobe hCprobe
  have hγ' : γ < 1/6 := by linarith
  obtain ⟨Nl, hlocal⟩ := localClassification_of_bulk_eventually B.toVlasovBackground
    (β := β) params hγ' hA₀ B.hTbar hC₁.le hε
  let qf := Cq * (1 + Real.log Cq) ^ 2
  let K := min ((4 * C ^ 2 * Cq ^ 2)⁻¹) (((8 * C ^ 3) * qf)⁻¹)
  have hK : 0 < K := by
    have hqf : 0 < qf := by dsimp [qf]; positivity [Real.log_nonneg hCq]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨Nm, hmatchEvent⟩ := Filter.eventually_atTop.1
    (eventually_log_lt_power params.chi_pos (show 0 < A₀ / K by positivity))

  let Nr := max Nsc Nm
  let N₀ := max (max Nb Nl) (max 3 ⌈Nr⌉₊)
  refine ⟨N₀,?_⟩
  intro N hN P input
  obtain ⟨Ω,inst,S,ω,s,hP,hstate,hsep,hprobe,htree,harm,hlocaltree,htest⟩ := input
  have hNb : Nb ≤ N := by dsimp [N₀] at hN; omega
  have hNl : Nl ≤ N := by dsimp [N₀] at hN; omega
  have hN3 : 3 ≤ N := by dsimp [N₀] at hN; omega
  have hNr : Nr ≤ P.N := by
    rw [hP.2.2.2.2.1]
    exact (Nat.le_ceil Nr).trans (by exact_mod_cast (show ⌈Nr⌉₊ ≤ N by dsimp [N₀] at hN; omega))
  have hNm := (le_max_right Nsc Nm).trans hNr
  have sc := hsc P.N ((le_max_left Nsc Nm).trans hNr)
  obtain ⟨hcomp, hgroups, hrem, _⟩ :=
    hbulk N hNb S ω s P hP hstate hsep hprobe htree harm
  have hrem' i A hA t (ht : t ∈ Icc (0 : ℝ) s) := hrem i A hA t ht.1 ht.2
  obtain ⟨hiso, hclass⟩ := hlocal hNl hP ⟨hcomp, hgroups, hrem'⟩ htest hlocaltree
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hN1 : 1 < P.N := by linarith
  have hsT : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
  have hz : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, hP.2.2.2.1 ▸ hP.1⟩
  have hq0 (e : LocalEdge P) : P.N ^ (-(1 / 3 : ℝ)) ≤ e.initialScale :=
    (localPair_trace_of_bulk hP hN3 hA₀ hgroups e.property.2.2 hz).1
  let profile (e : LocalEdge P) : Option (PulseProfile P e.left e.right) :=
    if he : e.IsolatedAtSpeed B.toVlasovBackground ε then some (hprofile hP hgroups e he).choose
    else none
  have hprof (e : LocalEdge P) (F : PulseProfile P e.left e.right) (hF : profile e = some F) :
      F.Q = e.initialScale ∧ F.c = c ∧ F.C = C ∧ F.Cq = Cq ∧ pulseTheta P.N F.p F.Q ≤ Θ := by
    unfold profile at hF
    split at hF
    · rename_i he
      have hEq := Option.some.inj hF
      rw [← hEq]
      exact (hprofile hP hgroups e he).choose_spec
    · simp at hF
  let cw := (A₀ * Real.log P.N)⁻¹ * K
  have hL : 0 < Real.log P.N := Real.log_pos hN1
  have hl : P.N ^ (-params.chi) ≤ cw := by
    have hh := hmatchEvent P.N hNm
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK] at hh
    rw [Real.rpow_neg P.hN.le]
    have hAP : 0 < A₀ * Real.log P.N := mul_pos hA₀ hL
    have hχ : 0 < P.N ^ params.chi := Real.rpow_pos_of_pos P.hN _
    change (P.N ^ params.chi)⁻¹ ≤ (A₀ * Real.log P.N)⁻¹ * K
    rw [← div_eq_inv_mul, inv_eq_one_div, div_le_div_iff₀ hχ hAP]
    simpa only [one_mul, mul_comm] using hh.le
  have hmass (e : LocalEdge P) (F : PulseProfile P e.left e.right) (hF : profile e = some F) :
      cw * F.Wscale ≤ (e.omega B.T B.Tbar A₀).real univ := by
    obtain ⟨_, _, hFC, hFq, _⟩ := hprof e F hF
    have hqeq : F.qFactor = qf := by unfold PulseProfile.qFactor qf; rw [hFq]
    have hW := F.totalWeight_lower B.hT hA₀ hN3P hsT
    rw [hFC, hFq, hqeq, ← mul_assoc] at hW
    rw [show (e.omega B.T B.Tbar A₀).real univ = P.totalWeight e.left e.right B.T A₀ from
      P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT B.hTbar hA₀ hN3P hsT]
    exact hW
  obtain ⟨hnb, hmatch, _⟩ := htest.angular_matching hN1 hl profile hq0
    (fun e F hF => (hprof e F hF).1) hmass

  have hiff (e : LocalEdge P) :
      (∃ F, profile e = some F) ↔ e.IsolatedAtSpeed B.toVlasovBackground ε := by
    unfold profile
    by_cases he : e.IsolatedAtSpeed B.toVlasovBackground ε <;> simp [he]
  refine ⟨hP.2.2.2.2.1,hP.2.2.1,hsT.trans B.hT_le_one,_,hmatch,?_,?_⟩
  · rintro e ⟨F,he,ang⟩
    refine ⟨?_,⟨ε,hε,(hiff e).mp ⟨F,he⟩⟩,F,ang⟩
    have mass := hmass e F he
    have eq : P.N * F.Q ^ 2 * pulseTheta P.N F.p F.Q ^ 2 = F.Wscale := by
      unfold pulseTheta PulseProfile.Wscale pulseAmp
      have := P.hN.ne'
      have := F.hQ.ne'
      have := F.p_pos.ne'
      field_simp
    rw [← eq] at mass
    have lower := local_angle_weight P.hN F.hQ.le ang hl ((Real.rpow_nonneg P.hN.le _).trans ang) mass
    have sq := pow_le_pow_left₀ (Real.rpow_nonneg P.hN.le _)
      ((hq0 e).trans_eq (hprof e F he).1.symm) 2
    apply le_trans _ lower
    apply le_trans _ (mul_le_mul_of_nonneg_left sq (Real.rpow_nonneg P.hN.le _))
    rw [← Real.rpow_natCast,← Real.rpow_mul P.hN.le,← Real.rpow_add P.hN]
    exact le_of_eq (congrArg (fun x : ℝ => P.N ^ x) (by push_cast; ring))
  intro e u hu
  rcases hclass e with he|hw|⟨hw,ho⟩
  · obtain ⟨F,hF⟩ := (hiff e).mpr he
    obtain ⟨hQ,hc',_,_,hθ⟩ := hprof e F hF
    left
    exact ⟨peak e F hu hc' ((hq0 e).trans_eq hQ.symm)
      (hθ.trans ((le_max_left ..).trans (le_max_right ..)))
      ((le_max_right ..).trans (le_max_right ..)),fun h => ⟨F,hF,h⟩⟩
  · exact Or.inr (weak e B hP.2.2.1 hu hsT sc hw)
  · have tr := (localPair_trace_of_bulk hP hN3 hA₀ hgroups e.property.2.2
      (show P.t₁ ∈ Icc 0 P.t₁ from ⟨hz.2,le_rfl⟩)).2
    exact Or.inr (recent_input e B hP.2.2.1 hu hsT sc hA₀ htr tr hw ho)

set_option maxHeartbeats 2000000 in
theorem marked_repeat (B : ExtendedBackground) (p : LocalTestParams)
    {β γ Cstar Cprobe K : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hCstar : 0 < Cstar) (hCprobe : 0 < Cprobe) (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ P Q : GroupSystem N, Prefix B p β γ Cstar A Cprobe P →
      Prefix B p β γ Cstar A Cprobe Q →
      ∃ M : Set (LocalEdge P), IsMatching LocalEdge.Adj M ∧
        (∀ e ∈ M, Bright B p A e) ∧
        ∀ (e : LocalEdge P) (f : LocalEdge Q), e.left = f.left → e.right = f.right →
          let m := cost K (N : ℝ) (min P.t₁ Q.t₁) (radius e) (radius f)
          m ≤ C ∧ (e ∉ M → m ≤ (N : ℝ) ^ (-p.chi/5)) := by
  obtain ⟨c,L,hc,hL,prep⟩ := prepare_marked B p hβ hβγ hγ hCstar hCprobe
  have hl := zero_lt_one.trans_le hL
  let U := 2*(K/c)*L^(2:ℝ)
  let V := K/c*(L+1)
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hh : -p.chi/4 < -p.chi/5 := by linarith [p.chi_pos]
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((power hh hu).and ((power hh hv).and
    (power hh (show 0 ≤ 12*K by positivity))))
  refine ⟨1 + U * L^(1/4:ℝ),by positivity,?_⟩
  intro A ha
  obtain ⟨n₀,hprep⟩ := prep A ha
  refine ⟨max n₀ (max 1 ⌈n⌉₊),?_⟩
  intro N hN P Q hp hq
  obtain ⟨np,hp0,hp1,M,hm,mark,pe⟩ := hprep N (by omega) P hp
  obtain ⟨nq,hq0,_,_,_,_,qe⟩ := hprep N (by omega) Q hq
  rw [np] at pe
  rw [nq] at qe
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h0 := zero_lt_one.trans_le h1
  have hz : 0 < z p N := Real.rpow_pos_of_pos h0 _
  have hz1 : z p N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [p.chi_pos])
  have ht : (N:ℝ)^(-p.chi/5) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [p.chi_pos])
  obtain ⟨u,v,w⟩ := hn N ((Nat.le_ceil n).trans (by exact_mod_cast (show ⌈n⌉₊ ≤ N by omega)))
  refine ⟨M,hm,mark,?_⟩
  intro e f _ _
  let s := min P.t₁ Q.t₁
  have hs : 0 ≤ s := le_min (hp0 ▸ P.ht) (hq0 ▸ Q.ht)
  have hr := regular e hp0 (min_le_left P.t₁ Q.t₁)
  have hq' := regular f hq0 (min_le_right P.t₁ Q.t₁)
  have cap : 1 ≤ 1 + U * L^(1/4:ℝ) := le_add_of_nonneg_right (by positivity)
  have finish {x : ℝ} (h : x ≤ (N:ℝ)^(-p.chi/5)) :
      x ≤ 1 + U * L^(1/4:ℝ) ∧ (e ∉ M → x ≤ (N:ℝ)^(-p.chi/5)) :=
    ⟨h.trans (ht.trans cap),fun _ => h⟩
  rcases pe e s (min_le_left ..) with ⟨F,hF⟩|F <;>
    rcases qe f s (min_le_right ..) with ⟨G,_⟩|G
  · have a := both h0 hk hs hr hq' hc hL F G
    have bound {x : ℝ} (h : min F.θ G.θ ≤ x) :=
      a.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min F.nonneg G.nonneg) h
        (by norm_num : (0:ℝ) ≤ 1/4)) hu)
    refine ⟨(bound ((min_le_left ..).trans F.cap)).trans (le_add_of_nonneg_left zero_le_one),?_⟩
    intro he
    have small := bound ((min_le_left ..).trans (le_of_not_ge (mt hF he)))
    rw [← Real.rpow_mul h0.le,show -p.chi*(1/4:ℝ) = -p.chi/4 by ring] at small
    exact small.trans u
  · exact finish ((single h0 hk hs hr hq' hc hL hz hz1 F G).trans v)
  · exact finish (symm.le.trans ((single h0 hk hs hq' hr hc hL hz hz1 G F).trans v))
  · have hb : b N ≤ z p N := by
      apply Real.rpow_le_rpow_of_exponent_le h1
      have hχ := p.chi_le_ten_neg4
      norm_num at hχ
      linarith
    exact finish ((neither h0 hk hs hr hq' ((min_le_left ..).trans hp1)
      (Real.rpow_pos_of_pos h0 _) hb hz1 F G).trans w)


theorem exceptional_edges (B : ExtendedBackground) (p : LocalTestParams)
    {β γ Cstar Cprobe K A : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hCstar : 0 < Cstar) (hCprobe : 0 < Cprobe) (hk : 0 ≤ K) (ha : 0 < A) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P Q : GroupSystem N, Prefix B p β γ Cstar A Cprobe P →
      Prefix B p β γ Cstar A Cprobe Q →
      ∀ (e : LocalEdge P) (f : LocalEdge Q), e.left = f.left → e.right = f.right →
        let m := cost K (N : ℝ) (min P.t₁ Q.t₁) (radius e) (radius f)
        ((N:ℝ)^(-(p.chi/5)) < m → Bright B p A e ∧ Bright B p A f) ∧
        (∀ ε : ℝ, 2*ε < 1/10 → (e.omega B.T B.Tbar A).real univ ≤ P.N^(2*ε) →
          m ≤ (N:ℝ)^(-(p.chi/5))) := by
  obtain ⟨_,_,r⟩ := marked_repeat B p hβ hβγ hγ hCstar hCprobe hk
  obtain ⟨n,t⟩ := r A ha
  refine ⟨max 2 n,?_⟩
  intro N hN P Q hp hq e f l r m
  obtain ⟨M,_,x,y⟩ := t N (by omega) P Q hp hq
  obtain ⟨T,_,a,b⟩ := t N (by omega) Q P hq hp
  have both (h : (N:ℝ)^(-(p.chi/5)) < m) : Bright B p A e ∧ Bright B p A f := by
    rw [show -(p.chi/5) = -p.chi/5 by ring] at h
    constructor
    · apply x e
      by_contra no
      exact h.not_ge ((y e f l r).2 no)
    apply a f
    by_contra no
    have bad := (b f e l.symm r.symm).2 no
    rw [min_comm,Repeat.symm] at bad
    exact h.not_ge bad
  refine ⟨both,?_⟩
  intro ε small outside
  by_contra! bad
  obtain ⟨_,_,_,_,_,sys,_⟩ := hp
  have np : 1 < P.N := by rw [sys.2.2.2.2.1]; exact_mod_cast (show 1 < N by omega)
  have h := p.chi_le_ten_neg4
  norm_num at h
  exact (Real.rpow_lt_rpow_of_exponent_lt np
    (by linarith : 2*ε < 1/3-3*p.chi)).not_ge ((both bad).1.1.trans outside)
end CoulombR3.Section3

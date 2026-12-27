import CoulombR3.Section2.RepeatPrepare
open MeasureTheory Set Filter
namespace CoulombR3.Section2.Repeat
open CoulombR3.Section1

set_option maxHeartbeats 2000000 in
theorem lemma_2_4_repeat_physical (B : ExtendedBackground) (p : LocalTestParams)
    {β γ Cstar Cprobe K : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hCstar : 0 < Cstar) (hCprobe : 0 < Cprobe) (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ P Q : GroupSystem N, Prefix B p β γ Cstar A Cprobe P →
      Prefix B p β γ Cstar A Cprobe Q →
      ∃ M : Set (LocalEdge P), IsMatching LocalEdge.Adj M ∧
        ∀ (e : LocalEdge P) (f : LocalEdge Q), e.left = f.left → e.right = f.right →
          let m := cost K (N : ℝ) (min P.t₁ Q.t₁) (radius e) (radius f)
          m ≤ C ∧ (e ∉ M → m ≤ (N : ℝ) ^ (-p.chi/5)) := by
  obtain ⟨c,L,hc,hL,prep⟩ := prepare B p hβ hβγ hγ hCstar hCprobe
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
  obtain ⟨np,hp0,hp1,M,hm,pe⟩ := hprep N (by omega) P hp
  obtain ⟨nq,hq0,_,_,_,qe⟩ := hprep N (by omega) Q hq
  rw [np] at pe
  rw [nq] at qe
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h0 := zero_lt_one.trans_le h1
  have hz : 0 < z p N := Real.rpow_pos_of_pos h0 _
  have hz1 : z p N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [p.chi_pos])
  have ht : (N:ℝ)^(-p.chi/5) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [p.chi_pos])
  obtain ⟨u,v,w⟩ := hn N ((Nat.le_ceil n).trans (by exact_mod_cast (show ⌈n⌉₊ ≤ N by omega)))
  refine ⟨M,hm,?_⟩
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
end CoulombR3.Section2.Repeat

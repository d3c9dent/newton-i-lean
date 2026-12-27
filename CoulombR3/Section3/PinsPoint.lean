import CoulombR3.Section3.PinsView
import CoulombR3.Section2.SyncJoin
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}


def scaleBudget (N d w : ℝ) := N^(-1/2+d) * w^(-1/2:ℝ)
def pointFailure (B : ExtendedBackground) (A d : ℝ) (e : LocalEdge P) :=
  {t | scaleBudget P.N d ((e.omega B.T B.Tbar A).real univ) < scaleAt e t}

lemma point_bound {N w A d C : ℝ} (hn : 0 < N) (hw : 0 < w) (ha : 0 < A)
    (h : (4*C/A)*Real.log N^3 ≤ N^d) :
    C * Real.log N^3 / (A*N*scaleBudget N d w^2) ≤ N^(-d) * w / 4 := by
  have den : A*N*scaleBudget N d w^2 = A*(N^d)^2 / w := by
    unfold scaleBudget
    rw [mul_pow,← Real.rpow_mul_natCast hw.le,← Real.rpow_mul_natCast hn.le,
      show (-1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one,
      show (-1/2+d)*(↑(2:ℕ):ℝ) = -1+d*2 by push_cast; ring,
      Real.rpow_add hn,Real.rpow_neg_one,show N^(d*2)=(N^d)^2 by rw [← Real.rpow_mul_natCast hn.le];norm_num]
    field_simp
  rw [den,Real.rpow_neg hn.le]
  have t : 0 < N^d := by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ ha] at h
  field_simp
  nlinarith

theorem point_rare (B : ExtendedBackground) (p : LocalTestParams)
    {β γ C A c d : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hC : 0 < C) (hc : 0 < c) (ha : 0 < A) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : GroupSystem n), Prefix B p β γ C A c P →
      ∀ e : LocalEdge P, (e.omega B.T B.Tbar A).real (pointFailure B A d e) ≤
        P.N^(-d) * (e.omega B.T B.Tbar A).real univ / 4 := by
  obtain ⟨D,dp,raw⟩ := outreach (bulkKStar β) B.L0 1 B.C0 B.Emax B.hL0 zero_le_one
    (zero_lt_one.trans_le B.hC0) B.hEmax
  obtain ⟨_,_,_,_,n₁,bulk⟩ := proposition_bulk_proof B.toVlasovBackground β γ hβ hβγ hγ
    C hC A ha c hc
  obtain ⟨n₂,small⟩ := bulk_exists_log_pow_le_rpow hd 3 (4*D/A) (by positivity)
  filter_upwards [eventually_ge_atTop n₁,eventually_ge_atTop n₂,eventually_ge_atTop 3] with n h k n3
  rintro P ⟨_,_,S,ω,s,sys,state,sep,probe,tree,arm,_⟩ e
  obtain ⟨_,groups,_⟩ := bulk n h S ω s P sys state sep probe tree arm
  obtain ⟨m,hm,U,i,j,N,t,L,G,C₀,M,sim,eq,out⟩ := point_view sys groups e
  have tn : 3 ≤ P.N := by rw [sys.2.2.2.2.1]; exact_mod_cast n3
  have pos := (omega_law e sys.2.2.1 B.hT B.hTbar ha tn).pos
  let b := scaleBudget P.N d ((e.omega B.T B.Tbar A).real univ)
  have bp : 0 < b := by unfold b scaleBudget; positivity [P.hN]
  have st : U.t₁ ≤ B.T := t.trans_le (sys.2.2.2.1.trans_le sys.2.1)
  have u := raw m hm U L G C₀ M i j sim B.T B.Tbar A b B.hT st B.hTbar ha bp
  rw [← eq,← out,N] at u
  exact u.trans (point_bound P.hN pos ha (by rw [sys.2.2.2.2.1]; exact small n k))

end
end CoulombR3.Section3.Pins

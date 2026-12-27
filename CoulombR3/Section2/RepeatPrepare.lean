import CoulombR3.Section2.RepeatInput
open MeasureTheory Set Filter
namespace CoulombR3.Section2.Repeat
open CoulombR3.Section1

def Prefix (B : ExtendedBackground) (params : LocalTestParams) (β γ Cstar A₀ Cprobe : ℝ)
    {N : ℕ} (P : GroupSystem N) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (S : CharacteristicSample B.toVlasovBackground N Ω)
    (ω : Ω) (s : ℝ),
        IsPhysicalSystem B.toVlasovBackground S ω s P ∧
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) ∧
        (∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) ∧
        probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω ∧
        bulkTreeCondition P B.T A₀ (bulkK0 β) ∧
        bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar ∧
        (∀ e f : LocalEdge P, e.Adj f →
          (e.omega B.T B.Tbar A₀).real univ * (f.omega B.T B.Tbar A₀).real univ ≤
            P.N ^ (1 + params.deltaStar)) ∧
        NoStrictPhysicalLocalTests P params B.T B.Tbar A₀ 

def Ready (params : LocalTestParams) (c L : ℝ) {N : ℕ} (P : GroupSystem N) : Prop :=
  P.N = N ∧ P.t₀ = 0 ∧ P.t₁ ≤ 1 ∧ ∃ M : Set (LocalEdge P), IsMatching LocalEdge.Adj M ∧
    ∀ e : LocalEdge P, ∀ s ≤ P.t₁,
      (∃ F : Peak P.N s c L (radius e), P.N ^ (-params.chi) ≤ F.θ → e ∈ M) ∨
      Diffuse P.N s (z params P.N) (b P.N) (radius e)

set_option maxHeartbeats 5000000 in
theorem prepare (B : ExtendedBackground) (params : LocalTestParams) {β γ Cstar Cprobe : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hCstar : 0 < Cstar) (hCprobe : 0 < Cprobe) :
    ∃ c L : ℝ, 0 < c ∧ 1 ≤ L ∧ ∀ A₀ : ℝ, 0 < A₀ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ P : GroupSystem N, Prefix B params β γ Cstar A₀ Cprobe P → Ready params c L P := by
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
  refine ⟨hP.2.2.2.2.1,hP.2.2.1,hsT.trans B.hT_le_one,_,hmatch,?_⟩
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
end CoulombR3.Section2.Repeat

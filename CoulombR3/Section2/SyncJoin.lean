import CoulombR3.Section2.SyncPhysical
open Filter SimpleGraph Set MeasureTheory
open scoped Classical Topology
namespace CoulombR3.Section2.Sync
open CoulombR3.Section1
set_option maxHeartbeats 3000000
theorem physical_windows (B : ExtendedBackground)
    (params : LocalTestParams) {β γ Cstar A₀ Cprobe : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1 / 20)
    (hCstar : 0 < Cstar) (hA₀ : 0 < A₀) (hCprobe : 0 < Cprobe) :
    ∃ ε K M : ℝ, 0 < ε ∧ 0 < K ∧ 1 ≤ M ∧ ∃ N₀ : ℕ,
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
        IsPhysicalSystem B.toVlasovBackground S ω s P →
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
        (∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
        probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω →
        bulkTreeCondition P B.T A₀ (bulkK0 β) →
        bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar →
        (∀ e f : LocalEdge P, e.Adj f →
          (e.omega B.T B.Tbar A₀).real univ * (f.omega B.T B.Tbar A₀).real univ ≤
            P.N ^ (1 + params.deltaStar)) →
        NoStrictPhysicalLocalTests P params B.T B.Tbar A₀ →
        ∀ e : LocalEdge P,
          let w := (e.omega B.T B.Tbar A₀).real univ
          let q := edgeQ e B.T B.Tbar A₀ P.t₁
          let iso := e.IsolatedAtSpeed B.toVlasovBackground ε
          (P.N^(2*params.lam) ≤ w → iso) ∧
          (iso → P.N^(-1/10:ℝ) ≤ w → ∃ F : PulseProfile P e.left e.right,
            F.Q = e.initialScale ∧ Window q F.h F.tau (K*Real.log P.N^2) M) ∧
          (¬ iso → P.N^(-params.a/2) < (e.dStar B.Tbar).real univ →
            ∃ z ∈ Icc (-B.Tbar) B.T,
                                      let r := P.N^(-(3/100:ℝ))
                                      (e.omega B.T B.Tbar A₀).real {t | r < |t-z|} ≤ P.N^(-(1/1000:ℝ)) ∧
                                      Icc (q (1/10)) (q (9/10)) ⊆ Icc (z-r) (z+r)) := by
  classical
  obtain ⟨ε, c, C, Cq, Θ, hε, hc, hC, hCq, hΘ, hprofile⟩ := localProfiles_of_bulk B β
  obtain ⟨R, I, hR, _, _, hbounds⟩ := localPair_profile_bounds B.toVlasovBackground β
  obtain ⟨C₁, _, hC₁, _, Nb, hbulk⟩ :=
    proposition_bulk_proof B.toVlasovBackground β γ hβ hβγ hγ Cstar hCstar A₀ hA₀ Cprobe hCprobe
  have hγ' : γ < 1/6 := by linarith
  obtain ⟨Nl, hlocal⟩ := localClassification_of_bulk_eventually B.toVlasovBackground
    (β := β) params hγ' hA₀ B.hTbar hC₁.le hε
  obtain ⟨K,M,Ni,hK,hM,hi⟩ := isolated_window B.hT B.hTbar hA₀ hR hc hC hCq
  obtain ⟨Nj,hj⟩ := recent_window params B.hT B.hTbar hA₀
  let Nr := max Ni Nj
  let N₀ := Nb + Nl + ⌈Nr⌉₊
  refine ⟨ε,K,M,hε,hK,hM,N₀,?_⟩
  intro N hN Ω _ S ω s P hP hstate hsep hprobe htree harm hlocaltree htest
  have hNb : Nb ≤ N := by dsimp [N₀] at hN; omega
  have hNl : Nl ≤ N := by dsimp [N₀] at hN; omega
  have hNr : Nr ≤ P.N := by
    rw [hP.2.2.2.2.1]
    exact (Nat.le_ceil Nr).trans (by exact_mod_cast (show ⌈Nr⌉₊ ≤ N by dsimp [N₀] at hN; omega))
  obtain ⟨hcomp, hgroups, hrem, _⟩ :=
    hbulk N hNb S ω s P hP hstate hsep hprobe htree harm
  have hrem' i A hA t (ht : t ∈ Icc (0 : ℝ) s) := hrem i A hA t ht.1 ht.2
  obtain ⟨hiso, hclass⟩ := hlocal hNl hP ⟨hcomp, hgroups, hrem'⟩ htest hlocaltree
  have hsT : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
  intro e w q iso
  refine ⟨hiso e,?_,?_⟩
  · intro he hw
    obtain ⟨F,hQ,hFc,hFC,hFq,_⟩ := hprofile hP hgroups e he
    have hpR : F.p ≤ R := by
      have hh := (hbounds hP hgroups e.left e.right e.property.2.2).1 F.tau F.htau
      unfold PulseProfile.p
      linarith only [hh, norm_nonneg (P.vRel e.left e.right F.tau),
        inv_nonneg.mpr (Real.sqrt_nonneg (P.N * P.r e.left e.right F.tau))]
    exact ⟨F,hQ,hi e F ((le_max_left ..).trans hNr) hsT hFc hFC hFq hpR hw⟩
  · intro he hd
    have h := ((hclass e).resolve_left he).resolve_left (not_le.mpr hd)
    exact hj e ((le_max_right ..).trans hNr) hP.2.2.1 hsT hd h.2

end CoulombR3.Section2.Sync


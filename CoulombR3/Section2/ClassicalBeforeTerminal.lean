import CoulombR3.Section2.PositiveData
import CoulombR3.Section2.BeforeTerminal
open MeasureTheory Set Filter SimpleGraph
open scoped Interval ENNReal
namespace CoulombR3.Section2.Background.PositiveData
open CoulombR3.Section1 CoulombR3.Section2.ExtendedBackground CoulombR3.Section2.Repeat
universe u
variable {a₀ T₀ : ℝ} (sol : PositiveData a₀ T₀)
set_option maxHeartbeats 1500000

theorem classical_two_time_lintegral_le :
    ∀  {t t' : ℝ}
    (ht : t ∈ Icc (-sol.extended.Tbar) sol.extended.T) (ht' : t' ∈ Icc (-sol.extended.Tbar) sol.extended.T) (hne : t ≠ t')
    {g : R3 × R3 → ℝ≥0∞} (hg : Measurable g),
    ∫⁻ z : PhasePoint, g ((sol.extended.Ψ 0 t z).1, (sol.extended.Ψ 0 t' z).1) ∂(phaseDensity (sol.extended.f 0)) ≤
      ENNReal.ofReal (sol.extended.Cf * (15 / 14 : ℝ) ^ 3 * (|t - t'| ^ 3)⁻¹) *
        ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) := by
  exact @ExtendedBackground.two_time_lintegral_le sol.extended

theorem classical_lemma_2_2_Wone :
    ∀  {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-sol.extended.Tbar) sol.extended.T)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    {Xpos Xvel : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel),
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (sol.extended.Ψ 0 s z).1) (fun s => (sol.extended.Ψ 0 s z).2)
          ∂(phaseDensity (sol.extended.f 0)) ≤
      ENNReal.ofReal (sol.extended.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) * volume J := by
  exact @ExtendedBackground.lemma_2_2_Wone sol.extended

theorem classical_lemma_2_2_WB2 :
    ∀  {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-sol.extended.Tbar) sol.extended.T)
    {C3 b lam p q : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hlam : 0 < lam) (hp : 0 < p) (hq : 0 < q)
    {Xpos Xvel Zpos : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos),
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (sol.extended.Ψ 0 s z).1) (fun s => (sol.extended.Ψ 0 s z).2) *
          (BTest J b lam (fun s => (sol.extended.Ψ 0 s z).1) Zpos) ^ 2 ∂(phaseDensity (sol.extended.f 0)) ≤
      ENNReal.ofReal (sol.extended.C_WB2 C3 / b ^ 2) * volume J := by
  exact @ExtendedBackground.lemma_2_2_WB2 sol.extended

theorem classical_lemma_2_2_WW :
    ∀  {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-sol.extended.Tbar) sol.extended.T)
    {C3 b p q p' q' L Rmax : ℝ}
    (hC3 : 0 < C3) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1)
    (hp' : 0 < p') (hq' : 0 < q') (hq'1 : q' ≤ 1)
    (hl_ge : b ≤ max (p / q') (p' / q))
    (_hL : 0 ≤ L) (hRmax : 0 ≤ Rmax)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax),
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (sol.extended.Ψ 0 s z).1) (fun s => (sol.extended.Ψ 0 s z).2) *
          WTest J C3 p' q' (fun s => (sol.extended.Ψ 0 s z).1) (fun s => (sol.extended.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (sol.extended.f 0)) ≤
      ENNReal.ofReal (sol.extended.C_WW C3 L Rmax * b / (q * q' * max (p / q') (p' / q))) *
        BTest J b (min 1 (max (p / q') (p' / q))) Xpos Zpos := by
  exact @ExtendedBackground.lemma_2_2_WW sol.extended

theorem classical_lemma_2_2_mixed :
    ∀  {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-sol.extended.Tbar) sol.extended.T)
    {C3 b lam p' q' Rmax : ℝ}
    (hC3 : 0 < C3) (hb : 0 < b) (hlam : 0 < lam) (hp' : 0 < p') (hq' : 0 < q') (hq'1 : q' ≤ 1)
    (hRmax : 0 ≤ Rmax)
    {Xpos Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax),
    ∫⁻ z : PhasePoint,
        BTest J b lam Xpos (fun s => (sol.extended.Ψ 0 s z).1) *
          WTest J C3 p' q' (fun s => (sol.extended.Ψ 0 s z).1) (fun s => (sol.extended.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (sol.extended.f 0)) ≤
      ENNReal.ofReal (sol.extended.C_mixed C3 Rmax) * BTest J b 1 Xpos Zpos := by
  exact @ExtendedBackground.lemma_2_2_mixed sol.extended

theorem classical_lemma_2_3_path :
    ∀  {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-sol.extended.Tbar) sol.extended.T)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {k : ℕ} (hk : 1 ≤ k) {p q : Fin (k + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i),
    sol.extended.pathExpectation J C3 Xpos Xvel Zpos Zvel k p q ≤
      ENNReal.ofReal (sol.extended.C_path C3 L R0 k) *
        ⨆ (lam : ℝ) (_ : lam ∈ Icc b 1), BTest J b lam Xpos Zpos := by
  exact @ExtendedBackground.lemma_2_3_path sol.extended

theorem classical_lemma_2_3_path_ge_three :
    ∀  {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-sol.extended.Tbar) sol.extended.T)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {m : ℕ} {p q : Fin (m + 3) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i),
    sol.extended.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q ≤
      ENNReal.ofReal (2 * sol.extended.C_path C3 L R0 (m + 2) / b) := by
  exact @ExtendedBackground.lemma_2_3_path_ge_three sol.extended

theorem classical_fan :
        ∃ (M₀ : ℕ) (Csep : ℝ), 0 < Csep ∧
      ∀ (A₀ Cstar : ℝ), 0 < A₀ → 0 < Cstar →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
        ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample sol.extended.toVlasovBackground N Ω),
        ∃ good : Set Ω, MeasurableSet good ∧
          1 - ((N : ℝ) ^ (-(2 : ℝ)) + Real.exp (-((N : ℝ) ^ gamma0)) + Csep / N) ≤ S.P.real good ∧
          ∀ ω ∈ good, ∀ {s : ℝ} {P : GroupSystem N},
          IsPhysicalSystem sol.extended.toVlasovBackground S ω s P →
          bulkArmCondition P sol.extended.T A₀ ⌊probeLog N⌋₊ Cstar →
          FanExtendedTree (bulkWeight P sol.extended.T A₀) (bulkWeight_symm P sol.extended.T A₀) ((N : ℝ) ^ (2 : ℝ)) →
          FanPathBound (presentGraph P sol.extended.T A₀) M₀ := by
  exact @proposition_2_2_fan_packing sol.extended

theorem classical_pulse :
    ∀  (β : ℝ),
    ∃ ε c C Cq Θ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ 1 ≤ Cq ∧ 0 < Θ ∧
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample sol.extended.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
        {P : GroupSystem N} (hP : IsPhysicalSystem sol.extended.toVlasovBackground S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn sol.extended.toVlasovBackground P s (bulkKStar β) U) →
        ∀ e : LocalEdge P, e.IsolatedAtSpeed sol.extended.toVlasovBackground ε →
          ∀ τ ∈ Icc 0 P.t₁, (∀ t ∈ Icc 0 P.t₁, P.r e.left e.right τ ≤ P.r e.left e.right t) →
          ∃ F : PulseProfile P e.left e.right,
            F.tau = τ ∧ F.Q = e.initialScale ∧ F.c = c ∧ F.C = C ∧ F.Cq = Cq ∧
            pulseTheta P.N F.p F.Q ≤ Θ := by
  exact @pulse_minimum_profile sol.extended

theorem classical_hard :
    ∀  (β : ℝ) {A₀ C₇ : ℝ}
    (ha : 0 < A₀) (h7 : 0 ≤ C₇),
    ∃ ε R₀ Cq : ℝ, 0 < ε ∧ 1 ≤ R₀ ∧ 1 ≤ Cq ∧ ∃ N₀ : ℝ,
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample sol.extended.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
        {P : GroupSystem N} (hP : IsPhysicalSystem sol.extended.toVlasovBackground S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn sol.extended.toVlasovBackground P s (bulkKStar β) U) →
        ∀ e : LocalEdge P, e.IsolatedAtSpeed sol.extended.toVlasovBackground ε →
          ∀ τ ∈ Icc 0 P.t₁, (∀ t ∈ Icc 0 P.t₁, P.r e.left e.right τ ≤ P.r e.left e.right t) →
          N₀ ≤ P.N → P.N ^ (7/10:ℝ) < (e.omega sol.extended.T sol.extended.Tbar A₀).real univ →
          (∀ u ∈ Icc 0 P.t₁, ‖localPairCorrection sol.extended.toVlasovBackground P e.left e.right u‖ ≤
            P.N ^ (-(3/10:ℝ))) →
          ∀ t ∈ Icc (-sol.extended.Tbar) P.t₁,
          P.r e.left e.right (max t 0) ≤ C₇ * P.r e.left e.right τ →
          let a := max t 0
          e.initialScale / Cq ≤ P.qScale e.left e.right a ∧
          P.qScale e.left e.right a ≤ Cq * e.initialScale ∧
          ‖pinY e t‖ + ‖pinV e t‖ ≤ 2 * R₀ * Cq * e.initialScale ∧
          let C₁ := 1 + 6 * (R₀ * Cq) ^ 2
          let c₁ := (16 * Cq ^ 2)⁻¹
          let H := P.N ^ (-(1 / 4 : ℝ))
          ∃ Z : KeplerSolution, Z.T = sol.extended.T ∧ Z.N = P.N ∧ Z.z a = (pinY e t + (a-t) • pinV e t) ∧ Z.v a = pinV e t ∧
            (∫ t in (0 : ℝ)..sol.extended.T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ C₁ * e.initialScale ∧
            (∫ t in (0 : ℝ)..P.t₁, P.N⁻¹ * ‖coulombK ((P.x e.left t - P.x e.right t)) - coulombK (Z.z t)‖) ≤
              P.N ^ (-(1 / 8 : ℝ)) ∧
            (a + H ≤ sol.extended.T →
              (c₁ / (4 * C₁)) * e.initialScale ≤ ‖Z.v (a + H)‖ ∧
              (∫ t in (a + H)..sol.extended.T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) ∧
            (H ≤ a →
              (c₁ / (4 * C₁)) * e.initialScale ≤ ‖Z.v (a - H)‖ ∧
              (∫ t in (0 : ℝ)..(a - H), (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) := by
  exact @hardpredict_physical sol.extended

theorem classical_local_list :
    ∀  {m : ℕ} (params : Fin m → LocalTestParams) {β γ Cstar A₀ Cprobe : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hs : 0 < Cstar) (ha : 0 < A₀) (hp : 0 < Cprobe),
    ∃ ε D d : Fin m → ℝ, (∀ i, 0 < ε i ∧ 0 < D i ∧ 0 < d i) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : Fin m,
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample sol.extended.toVlasovBackground N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
        IsPhysicalSystem sol.extended.toVlasovBackground S ω s P →
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ sol.extended.C0) →
        (∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
        probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω →
        bulkTreeCondition P sol.extended.T A₀ (bulkK0 β) →
        bulkArmCondition P sol.extended.T A₀ (Nat.floor (probeLog N)) Cstar →
        (∀ e f : LocalEdge P, e.Adj f →
          (e.omega sol.extended.T sol.extended.Tbar A₀).real univ * (f.omega sol.extended.T sol.extended.Tbar A₀).real univ ≤
            P.N ^ (1 + (params i).deltaStar)) →
        NoStrictPhysicalLocalTests P (params i) sol.extended.T sol.extended.Tbar A₀ →
        Nonempty (PhysicalLocalConclusion P sol.extended (params i) A₀ (ε i) (D i) (d i)) := by
  exact @proposition_2_4_local_list sol.extended

theorem classical_repeat :
    ∀  (p : LocalTestParams)
    {β γ Cstar Cprobe K : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hCstar : 0 < Cstar) (hCprobe : 0 < Cprobe) (hk : 0 ≤ K),
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ P Q : GroupSystem N, Prefix sol.extended p β γ Cstar A Cprobe P →
      Prefix sol.extended p β γ Cstar A Cprobe Q →
      ∃ M : Set (LocalEdge P), IsMatching LocalEdge.Adj M ∧
        ∀ (e : LocalEdge P) (f : LocalEdge Q), e.left = f.left → e.right = f.right →
          let m := cost K (N : ℝ) (min P.t₁ Q.t₁) (radius e) (radius f)
          m ≤ C ∧ (e ∉ M → m ≤ (N : ℝ) ^ (-p.chi/5)) := by
  exact @Repeat.lemma_2_4_repeat_physical sol.extended
theorem classical_mixed_width {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample sol.extended.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
    {P Q : GroupSystem N} (hP : IsPhysicalSystem sol.extended.toVlasovBackground S ω s P)
    {β A₀ K : ℝ} (hN3 : 3 ≤ N) (hA : 0 < A₀) (hk : 0 ≤ K)
    {G : SimpleGraph (Fin N)}
    (hg : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn sol.extended.toVlasovBackground P s (bulkKStar β) U)
    (e : LocalEdge P) (f : LocalEdge Q) (F : PulseProfile Q f.left f.right)
    (heq : Q.N = P.N) (ht : Q.t₁ ≤ sol.extended.T)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ min P.t₁ Q.t₁) :
    let H := bulkTraceConst sol.extended.toVlasovBackground β
    let L := A₀ * Real.log P.N
    let D := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let w := Q.totalWeight f.left f.right sol.extended.T A₀
    let v := P.totalWeight e.left e.right sol.extended.T A₀
    (∫ t in a..b, (1 + |t-F.tau| / F.h) *
        secantKernel K P.N (radius f t) (radius e t)) ≤
      K * (H+1) / F.c * (1 + 2 * Real.log (1 + F.Q * Q.t₁ / F.p) / F.c) *
        Real.sqrt (L/D) * Real.sqrt (w * (L*v)) := by
  exact Repeat.mixed_width_physical (B := sol.extended) hP hN3 hA hk hg e f F heq ht ha hab hb
end CoulombR3.Section2.Background.PositiveData

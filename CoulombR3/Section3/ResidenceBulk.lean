import CoulombR3.Section3.ResidenceWitness
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

def shellC (B : VlasovBackground) (β : ℝ) :=
  (TestGroup.shell_volume_bound (bulkKStar β) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (zero_lt_one.trans_le B.hC0) B.hEmax).choose

lemma shellC_pos (B : VlasovBackground) (β : ℝ) : 0 < shellC B β :=
  (TestGroup.shell_volume_bound (bulkKStar β) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (zero_lt_one.trans_le B.hC0) B.hEmax).choose_spec.1

def Trace (B : VlasovBackground) (β A : ℝ) (P : GroupSystem n) :=
  ∀ i j, i ≠ j → ∀ t ∈ Icc 0 P.t₁, ((P.r i j t)⁻¹)^2 ≤
    bulkTraceConst B β * A * P.N * Real.log P.N * P.totalWeight i j B.T A

theorem measured {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S outcome s P)
    {β A₀ : ℝ} (hN3 : 3 ≤ N) (hA₀ : 0 < A₀)
    {G : SimpleGraph (Fin N)}
    (hgroups : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    : Shell P (shellC B β) ∧ Trace B β A₀ P := by
  suffices ∀ i j : Fin N, i ≠ j →
      (∀ Q, 0 < Q → Q ≤ 1 → ∀ p, 0 < p →
        volume {t ∈ Icc 0 P.t₁ | Q/2 < P.qScale i j t ∧ P.qScale i j t ≤ Q ∧
          P.r i j t ≤ p} ≤ ENNReal.ofReal (shellC B β * p / Q)) ∧
      ∀ t ∈ Icc 0 P.t₁, ((P.r i j t)⁻¹)^2 ≤
        bulkTraceConst B β * A₀ * P.N * Real.log P.N * P.totalWeight i j B.T A₀ from
    ⟨fun i j h => (this i j h).1,fun i j h => (this i j h).2⟩
  intro i j hij
  have sim : P.sim i j := ⟨by rw [hP.2.2.2.2.2.2.1],hij⟩
  have sep t (ht : t ∈ Icc 0 P.t₁) : 0 < P.r i j t :=
    P.hsep i j sim.1 hij t (by simpa only [hP.2.2.1] using ht)
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G j
  obtain ⟨m, e, TG, _, hm, hmem, hTG0, hTG1, hTGN, hL, hC, hE, hG, hcls, hx, hv, _, _⟩ :=
    hgroups U ⟨i, j, rfl⟩
  have hi : i ∈ U := Finset.mem_union_left _ (by simp [bulkStrongComponent])
  have hj : j ∈ U := Finset.mem_union_right _ (by simp [bulkStrongComponent])
  obtain ⟨a, ha⟩ := (hmem i).1 hi
  obtain ⟨b, hb⟩ := (hmem j).1 hj
  have hsim : TG.sim a b := ⟨by simp [hcls], fun h => hij (ha ▸ hb ▸ congrArg e h)⟩
  have ht1 : TG.t₁ = P.t₁ := hTG1.trans hP.2.2.2.1.symm
  have hs : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hN3TG : 3 ≤ TG.N := hTGN ▸ hN3P
  have hJ : TG.J = Icc 0 P.t₁ := by rw [GroupSystem.J, hTG0, ht1]
  have hx_a (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.x a u = P.x i u := by
    rw [hx _ _ (hTG1 ▸ hu), ha]
  have hx_b (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.x b u = P.x j u := by
    rw [hx _ _ (hTG1 ▸ hu), hb]
  have hv_a (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.v a u = P.v i u := by
    rw [hv _ _ (hTG1 ▸ hu), ha]
  have hv_b (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.v b u = P.v j u := by
    rw [hv _ _ (hTG1 ▸ hu), hb]
  have hW : TG.totalWeight a b B.T A₀ ≤ P.totalWeight i j B.T A₀ :=
    GroupSystem.totalWeight_le_of_agree TG.toGroupSystem P a b i j hTGN hx_a hx_b hv_a hv_b hTG0 hP.2.2.1
      ht1.le hN3TG B.T A₀ B.hT hA₀ hsim sim sep

  have same (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
      TG.r a b t = P.r i j t ∧ TG.qScale a b t = P.qScale i j t := by
    have hh : t ∈ Icc 0 TG.t₁ := ht1.symm ▸ ht
    change _ ∧ TG.toGroupSystem.qScale a b t = _
    simp only [GroupSystem.qScale, GroupSystem.r, GroupSystem.vRel,
      hTGN, hx_a t hh, hx_b t hh, hv_a t hh, hv_b t hh]
    trivial
  constructor
  · intro Q hQ uQ p hp
    refine le_trans (measure_mono ?_) ((TestGroup.shell_volume_bound (bulkKStar β) B.L0 1
      B.C0 B.Emax B.hL0 zero_le_one (zero_lt_one.trans_le B.hC0) B.hEmax).choose_spec.2
        _ hm TG hL hG hC hE _ _ hsim Q hQ uQ p hp)
    rintro t ⟨ht,c⟩
    refine ⟨hJ.symm ▸ ht,?_⟩
    rwa [(same t ht).1,(same t ht).2]
  intro t ht
  have z := ((trace_bounds (bulkKStar β) B.L0 1 B.C0 B.Emax B.hL0 zero_le_one
    (zero_lt_one.trans_le B.hC0) B.hEmax).choose_spec.2 m hm TG hL hG hC hE
    B.hT (ht1.le.trans hs) hA₀ hsim).1 t (hJ.symm ▸ ht)
  rw [(same t ht).1,hTGN] at z
  exact z.trans (mul_le_mul_of_nonneg_left hW
    (mul_nonneg (mul_nonneg (mul_nonneg (bulkTraceConst_pos B β).le hA₀.le) P.hN.le)
      (log_pos_of_three_le hN3P).le))
end Residence

end
end CoulombR3.Section3.TwoChords

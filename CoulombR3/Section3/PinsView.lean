import CoulombR3.Section3.PinsBins
import CoulombR3.Section2.Outreach
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}


def scaleAt (e : LocalEdge P) (t : ℝ) :=
  let u := min (max t 0) P.t₁
  P.r e.left e.right u * P.qScale e.left e.right u

def PointView (B : VlasovBackground) (β : ℝ) (e : LocalEdge P) :=
  ∃ m ≤ bulkKStar β, ∃ (U : TestGroup m) (i j : Fin m),
    U.N = P.N ∧ U.t₁ = P.t₁ ∧ U.L₀ = B.L0 ∧ U.G = 1 ∧ U.C₀ = B.C0 ∧ U.Emax = B.Emax ∧
    U.sim i j ∧ (∀ T a A, e.omega T a A = U.pulseWeightMeasure i j T a A) ∧
      (∀ b : ℝ, {t | b < scaleAt e t} = outreachSet U i j b)

lemma point_view {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
    {β : ℝ}
    {G : SimpleGraph (Fin N)}
    (hgroups : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (d : LocalEdge P) : PointView B β d := by
  let i := d.left
  let j := d.right
  have hij : i ≠ j := d.property.1.ne
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G j
  obtain ⟨m, e, TG, _, hm, hmem, hTG0, hTG1, hTGN, hL, hC, hE, hG, hcls, hx, hv, _, _⟩ :=
    hgroups U ⟨i, j, rfl⟩
  have hi : i ∈ U := Finset.mem_union_left _ (by simp [bulkStrongComponent])
  have hj : j ∈ U := Finset.mem_union_right _ (by simp [bulkStrongComponent])
  obtain ⟨a, ha⟩ := (hmem i).1 hi
  obtain ⟨b, hb⟩ := (hmem j).1 hj
  have hsim : TG.sim a b := ⟨by simp [hcls], fun h => hij (ha ▸ hb ▸ congrArg e h)⟩
  have ht1 : TG.t₁ = P.t₁ := hTG1.trans hP.2.2.2.1.symm
  have hx_a (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.x a u = P.x i u := by
    rw [hx _ _ (hTG1 ▸ hu), ha]
  have hx_b (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.x b u = P.x j u := by
    rw [hx _ _ (hTG1 ▸ hu), hb]
  have hv_a (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.v a u = P.v i u := by
    rw [hv _ _ (hTG1 ▸ hu), ha]
  have hv_b (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.v b u = P.v j u := by
    rw [hv _ _ (hTG1 ▸ hu), hb]

  have z : 0 ≤ TG.t₁ := by rw [hTG1]; exact hP.1
  have r (u) (hu : u ∈ Icc 0 TG.t₁) :
      TG.toGroupSystem.r a b u = P.r d.left d.right u := by
    simp only [GroupSystem.r,hx_a u hu,hx_b u hu,i,j]
  have q (u) (hu : u ∈ Icc 0 TG.t₁) :
      TG.toGroupSystem.qScale a b u = P.qScale d.left d.right u := by
    simp only [GroupSystem.qScale,r u hu,GroupSystem.vRel,hv_a u hu,hv_b u hu,hTGN,i,j]
  refine ⟨m,hm,TG,a,b,hTGN,ht1,hL,hG,hC,hE,hsim,?_,?_⟩
  · intro T t A
    have h : (0:ℝ) ∈ Icc 0 TG.t₁ := ⟨le_rfl,z⟩
    have den : (fun u => ENNReal.ofReal (P.pulseWeightDensity d.left d.right T u))
        =ᵐ[volume.restrict (Ioc 0 TG.t₁)] (fun u => ENNReal.ofReal (TG.pulseWeightDensity a b T u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      simp only [GroupSystem.pulseWeightDensity,r u (Ioc_subset_Icc_self hu),
        q u (Ioc_subset_Icc_self hu),hTGN]
    unfold LocalEdge.omega GroupSystem.pulseWeightMeasure pulseTimeMeasure
      GroupSystem.pulseInitialWindow
    rw [← ht1,withDensity_congr_ae den,r 0 h,q 0 h,hTGN]
  intro b'
  ext t
  let u := min (max t 0) TG.t₁
  have h : u ∈ Icc 0 TG.t₁ := ⟨le_min (le_max_right ..) z,min_le_right ..⟩
  unfold scaleAt outreachSet
  rw [← ht1]
  change (b' < P.r d.left d.right u * P.qScale d.left d.right u) ↔
    b' < TG.toGroupSystem.r a b u * TG.toGroupSystem.qScale a b u
  rw [r u h,q u h]

lemma scale_cont (e : LocalEdge P) (h0 : P.t₀ = 0) : Continuous (scaleAt e) := by
  let r := P.r e.left e.right
  let q := P.qScale e.left e.right
  let u := fun t : ℝ => min (max t 0) P.t₁
  have z : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hr : ContinuousOn r (Icc 0 P.t₁) := (regular e h0 le_rfl).cont
  have v := (P.hv_cont e.left).sub (P.hv_cont e.right)
  rw [h0] at v
  have hq : ContinuousOn q (Icc 0 P.t₁) :=
    (continuousOn_const (c:=(1:ℝ))).inf ((hr.add v.norm).add
      ((continuousOn_const.mul hr).sqrt.inv₀ (fun u hu => (Real.sqrt_pos.mpr
        (mul_pos P.hN ((regular e h0 le_rfl).pos u hu))).ne')))
  exact (hr.mul hq).comp_continuous (show Continuous u by unfold u; fun_prop)
    (fun _ => ⟨le_min (le_max_right ..) z,min_le_right ..⟩)

end
end CoulombR3.Section3.Pins

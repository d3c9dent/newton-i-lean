import CoulombR3.Section3.VolumeTime
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


local notation "gm" => (fun (B : VlasovBackground) (β : ℝ) =>
  TestGroup.lemma_1_2 (bulkKStar β) B.L0 1 B.C0 B.Emax B.hL0 zero_le_one
    (lt_of_lt_of_le zero_lt_one B.hC0) B.hEmax)

def spanR (B : VlasovBackground) (β : ℝ) := 1+2*(gm B β).choose
def infR (B : VlasovBackground) (β : ℝ) := (gm B β).choose⁻¹

lemma boundsR (B : VlasovBackground) (β : ℝ) : 1 ≤ spanR B β ∧ 0 < infR B β := by
  have m := (gm B β).choose_spec.1
  unfold spanR infR
  exact ⟨by linarith,by positivity⟩

structure Ranges (P : GroupSystem n) (B : VlasovBackground) (A β : ℝ) (i j : Fin n) (t : ℝ) :
    Prop where
  root : ‖history P t i‖ ≤ spanR B β
  phase : phaseDiff P i j t ∈ FreePin.phase P.N (infR B β) (spanR B β)
  lower : P.N ^ (-(1 / 3 : ℝ)) ≤ P.qScale i j t
  trace : (P.r i j t)⁻¹ ^ 2 ≤ bulkTraceConst B β * A * P.N *
    Real.log P.N * bulkWeight P B.T A i j

theorem embed_pair {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {pt : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S pt s P)
    {β A₀ : ℝ} (hN3 : 3 ≤ N) (hA₀ : 0 < A₀)
    {G : SimpleGraph (Fin N)}
    (hgroups : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    {i j : Fin N} (hij : i ≠ j) {t : ℝ} (ht : t ∈ Icc 0 P.t₁) :
    Ranges P B A₀ β i j t := by
  have hc : P.cls = fun _ => 0 := hP.2.2.2.2.2.2.1
  have sim : P.sim i j := ⟨by rw [hc],hij⟩
  have sep (u) (hu : u ∈ Icc 0 P.t₁) : 0 < P.r i j u :=
    P.hsep i j sim.1 hij u (by rwa [hP.2.2.1])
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
  have ht' : t ∈ TG.J := hJ.symm ▸ ht

  have hh : t ∈ Icc 0 TG.t₁ := ht1.symm ▸ ht
  obtain ⟨u,_,v,_⟩ := (gm B β).choose_spec.2 m hm TG hL hG hC hE
  have x := u a t ht'
  have y := u b t ht'
  have r := v a b hsim t ht'
  rw [hx_a t hh,hv_a t hh] at x
  rw [hx_b t hh,hv_b t hh] at y
  have er : TG.r a b t = P.r i j t := by
    simp only [GroupSystem.r,hx_a t hh,hx_b t hh]
  rw [hTGN,er] at r
  have g := (gm B β).choose_spec.1
  have q := TG.qScale_ge_N_neg_third hsim ht'
  change _ ≤ TG.toGroupSystem.qScale a b t at q
  have eq : TG.toGroupSystem.qScale a b t = P.qScale i j t := by
    simp only [GroupSystem.qScale, GroupSystem.r, GroupSystem.vRel,
      hTGN,hx_a t hh,hx_b t hh,hv_a t hh,hv_b t hh]
  rw [eq,hTGN] at q
  refine ⟨?_,?_,q,?_⟩
  · change max ‖P.x i t‖ ‖P.v i t‖ ≤ _
    unfold spanR
    exact max_le (by linarith [norm_nonneg (P.v i t)]) (by linarith [norm_nonneg (P.x i t)])
  · change infR B β / P.N ≤ P.r i j t ∧ ‖P.x i t - P.x j t‖ ≤ spanR B β ∧
      ‖P.v i t - P.v j t‖ ≤ spanR B β
    unfold infR spanR
    have a := (div_le_iff₀ P.hN).mpr (show (gm B β).choose⁻¹ ≤ P.r i j t * P.N by
      rw [mul_comm]; simpa using one_div_le_one_div_of_le (inv_pos.mpr (mul_pos P.hN (sep t ht))) r)
    exact ⟨a,(norm_sub_le ..).trans (by linarith [norm_nonneg (P.v i t),norm_nonneg (P.v j t)]),
      (norm_sub_le ..).trans (by linarith [norm_nonneg (P.x i t),norm_nonneg (P.x j t)])⟩
  · have htrace := (Classical.choose_spec (trace_bounds (bulkKStar β) B.L0 1 B.C0 B.Emax
      B.hL0 zero_le_one (lt_of_lt_of_le zero_lt_one B.hC0) B.hEmax)).2
    have val := (htrace m hm TG hL hG hC hE (T:=B.T) (A₀:=A₀) B.hT
      (ht1.le.trans hs) hA₀ hsim).1 t ht'
    rw [er,hTGN] at val
    have pos := log_pos_of_three_le hN3P
    exact val.trans (mul_le_mul_of_nonneg_left hW
      (mul_nonneg (mul_nonneg (mul_nonneg (bulkTraceConst_pos B β).le hA₀.le) P.hN.le) pos.le))

end
end CoulombR3.Section3.TreeVolume

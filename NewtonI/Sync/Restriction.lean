import NewtonI.Sync.Prices

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Timing
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D K N L r b s : ℝ}

/-- Restrict two fixed densities to a shorter time window and change
the coefficient of the raw density on the entire support, including [-d,0]. -/
theorem shorter {x : ℝ} (F G : Weights.Density s d) (H : Weights.Density t d)
    (ht : t ∈ Icc 0 s) (hd : 0 < d)
    (hi : H.init = F.init + x*G.init)
    (hf : ∀ u ∈ Icc 0 t, H.f u = F.f u + x*G.f u)
    {S : Set ℝ} (hm : MeasurableSet S) :
    H.μ.real S = PrefixMass.mass F.μ S t + x*PrefixMass.mass G.μ S t := by
  have h₁ : Iic t ∩ S ∩ Icc (-d) 0 = S ∩ Icc (-d) 0 := by
    ext u
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.2.trans ht.1,h.1⟩,h.2⟩⟩
  have h₂ : Iic t ∩ S ∩ Ioc 0 s = S ∩ Ioc 0 t := by
    ext u
    exact ⟨fun h => ⟨h.1.2,h.2.1,h.1.1⟩,fun h => ⟨⟨h.2.2,h.1⟩,h.2.1,h.2.2.trans ht.2⟩⟩
  have h₃ : S ∩ Ioc 0 t ⊆ Icc 0 s :=
    (inter_subset_right.trans Ioc_subset_Icc_self).trans (Icc_subset_Icc_right ht.2)
  have hi' : (∫ u in S ∩ Ioc 0 t, H.f u) =
      (∫ u in S ∩ Ioc 0 t, F.f u) + x*(∫ u in S ∩ Ioc 0 t, G.f u) := by
    rw [← integral_const_mul,← integral_add (F.cont.integrableOn_Icc.mono_set h₃)
      ((G.cont.integrableOn_Icc.mono_set h₃).const_mul _)]
    exact setIntegral_congr_fun (hm.inter measurableSet_Ioc)
      (fun _ h => hf _ (Ioc_subset_Icc_self h.2))
  rw [H.apply hm hd,PrefixMass.mass,PrefixMass.mass,F.apply (measurableSet_Iic.inter hm) hd,
    G.apply (measurableSet_Iic.inter hm) hd,h₁,h₂,hi,hi']
  ring

theorem truncation (F : Weights.Density s d) (H : Weights.Density t d) (ht : t ∈ Icc 0 s) (hd : 0 < d)
    (hi : H.init = F.init) (hf : H.f = F.f) {S : Set ℝ} (hm : MeasurableSet S) :
    H.μ.real S = PrefixMass.mass F.μ S t := by
  simpa only [zero_mul,add_zero] using shorter (x:=0) F F H ht hd
    (by simpa using hi) (fun u _ => by simp [hf]) hm

theorem cont_mass (F : Weights.Density s d) (S : Set ℝ) :
    Continuous (PrefixMass.mass F.μ S) := by
  let := F.finite
  let := F.nonatomic
  exact PrefixMass.cont _ _

end
end NewtonI.Timing

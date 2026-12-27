import CoulombR3.Section3.OrbitLiouville
import CoulombR3.Section3.MomentTheorem
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal
namespace CoulombR3.Section3.Orbit
open Section1 Section2 Section2.Particles Diagonal
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]


variable {n : ℕ} {x y : State n} {a : ℝ}

variable {P Q : GroupSystem n}

def history (P : GroupSystem n) (t : ℝ) : State n := fun i => (P.x i t, P.v i t)

structure Physical (P : GroupSystem n) : Prop where
  zero : P.t₀ = 0
  size : P.N = n
  one : P.cls = fun _ => 0
  force : ∀ i t, P.F i t = 0
  bulk : ∀ i t, P.B i t = 0
  speed : P.u = P.v

theorem physical {B : ExtendedBackground} {p : LocalTestParams} {β γ C A c : ℝ}
    (h : Repeat.Prefix B p β γ C A c P) : Physical P := by
  obtain ⟨Ω,inst,S,sample,t,⟨_,_,z,_,s,_,o,f,b,_,u,_⟩,_⟩ := h
  exact ⟨z,s,o,f,b,u⟩

namespace Physical
variable (h : Physical P)
include h

lemma positive : 0 < (n:ℝ) := h.size ▸ P.hN
lemma nn : 0 ≤ P.t₁ := h.zero ▸ P.ht

lemma history_ok {t : ℝ} (ht : t ∈ Icc 0 P.t₁) : history P t ∈ safe 0 :=
  fun i j ne => P.hsep i j (by rw [h.one]) ne t (by rwa [h.zero])

lemma continuous : ContinuousOn (history P) (Icc 0 P.t₁) := by
  rw [← h.zero]
  exact continuousOn_pi.mpr (fun i => (P.hx_cont i).prodMk (P.hv_cont i))

lemma physical_integral {t : ℝ} (ht : t ∈ Icc 0 P.t₁) :
    history P t - history P 0 = ∫ u in (0:ℝ)..t, rhs (history P u) := by
  have z : (0:ℝ) ∈ Icc P.t₀ P.t₁ := by rw [h.zero]; exact ⟨le_rfl,ht.1.trans ht.2⟩
  have e : t ∈ Icc P.t₀ P.t₁ := by rwa [h.zero]
  have c : ContinuousOn (fun u => rhs (history P u)) (Icc 0 P.t₁) :=
    rhs_smooth.continuousOn.comp h.continuous (fun _ ht => h.history_ok ht)
  have int := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) ht.1
    (c.mono (Icc_subset_Icc_right ht.2))
  funext i
  let v : State n →L[ℝ] PhasePoint := ContinuousLinearMap.proj i
  have comp (L : PhasePoint →L[ℝ] R3) := (L.comp v).intervalIntegral_comp_comm int
  apply Prod.ext
  · exact (P.hx_int i 0 z t e).trans (comp (ContinuousLinearMap.fst ℝ R3 R3))
  · have q := P.hu_int i 0 z t e
    rw [h.speed,h.size] at q
    refine q.trans (Eq.trans ?_ (comp (ContinuousLinearMap.snd ℝ R3 R3)))
    congr 1
    funext u
    simp only [h.force,h.bulk,add_zero]
    change _ = (n:ℝ)⁻¹ • ∑ j, coulombK (P.x i u - P.x j u)
    congr 1
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro j _ out
    have eq : i = j := by simpa [h.one] using out
    subst j
    simp [coulombK]

lemma initial : history P 0 ∈ safe 0 := h.history_ok ⟨le_rfl,h.nn⟩

theorem realized {t : ℝ} (ht : t ∈ Icc 0 P.t₁) : history P t = run (history P 0) t := by
  let w : Path P.t₁ (State n) := ⟨_,continuousOn_iff_continuous_domRestrict.mp h.continuous⟩
  have ok : w ∈ tube (Seg P.t₁) (safe 0) := fun r _ => h.history_ok r.property
  have eq : defect h.nn rhs w = const (Seg P.t₁) (history P 0) := by
    apply ContinuousMap.ext
    intro r
    rw [defect,sub_apply,vol_apply,const_at,sub_eq_iff_eq_add',← sub_eq_iff_eq_add]
    change history P r - history P 0 = _
    rw [h.physical_integral r.property]
    apply intervalIntegral.integral_congr_Ioo_of_le r.property.1
    intro s hs
    rw [at_curve _ _ (show s ∈ Icc 0 P.t₁ from ⟨hs.1.le,hs.2.le.trans r.property.2⟩),
      act_apply rhs_smooth.continuousOn ok]
    rfl
  have e := defect_inj h.nn h.positive ok (track_mem _ h.positive h.initial)
    (eq.trans (track_eq h.nn h.positive h.initial).symm)
  exact (congrArg (fun f : Path P.t₁ (State n) => f ⟨t,ht⟩) e).trans
    (track_apply h.positive h.initial ⟨t,ht⟩)

end Physical

end
end CoulombR3.Section3.Orbit

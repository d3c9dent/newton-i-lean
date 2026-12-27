import NewtonI.Physical.Trial

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

open CoulombR3.Section2 Prefix Passage Local
namespace Trial
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t : ℝ}

variable {W U : ℝ}

theorem sufficient (s : R.Stopped) (hu : R.F ≤ U)
    (hw : ∀ f, R.G.adj e f → R.G.w f ≤ U)
    (h : 2*loss R.N A.b R.M R.q.K U ≤ W) :
    ∀ t ∈ R.P.J, ‖R.P.prim e.l e.r t‖+‖R.P.prim e.r e.l t‖ ≤ W := by
  have hc := R.P.controlled (R.mask s) e hu (fun _ hf => hw _ (R.adj.mpr hf))
  intro t ht
  exact (add_le_add (hc t ht).1 (hc t ht).2).trans (by rw [← two_mul]; exact h)

lemma control (s : R.Stopped) (hu : R.F ≤ U)
    (hw : ∀ f, R.G.adj e f → R.G.w f ≤ U)
    (h : 2*loss R.N A.b R.M R.q.K U ≤ W) : R.P.Controlled e.l e.r W := by
  intro t ht
  have he := R.sufficient s hu hw h t ht
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans he,
    (le_add_of_nonneg_left (norm_nonneg _)).trans he⟩

lemma neighbors_small (s : R.Stopped)
    (hw : ∀ f, R.G.adj e f → R.G.w f ≤ R.N^R.L.lamStar) :
    R.P.Controlled e.l e.r R.ε :=
  R.control s (Real.rpow_le_rpow_of_exponent_le R.one (Costs.beta_low R.L R.q.β_le))
    hw R.cost.star

lemma binary_errors (s : R.Stopped) (hb : R.P.tiny e) :
    R.P.Controlled e.l e.r R.ε := R.neighbors_small s (R.binary_neighbors s hb)

theorem heavy (s : R.Stopped) (h : R.N^(7/10:ℝ) < R.G.w e) :
    ∀ t ∈ R.P.J, ‖R.P.g e.l e.r t‖ ≤ R.N^(-(3/10:ℝ)) := by
  have hb : R.q.β ≤ 3/10+R.L.deltaStar := by
    have hl := R.L.hlamStar_lt
    norm_num at hl
    linarith [Costs.beta_low R.L R.q.β_le,R.L.hdelta_pos]
  have hf : R.F ≤ R.N^(3/10+R.L.deltaStar) := Real.rpow_le_rpow_of_exponent_le R.one hb
  have hh := (R.G.classification R.L R.ready.sizes.1 s.tests).2.2 e
  exact fun t ht => (norm_sub_le _ _).trans
    (R.sufficient s hf (fun f ha => (hh f ha h).1) R.cost.heavy t ht)

theorem isolation (s : R.Stopped) (he : R.G.isolated R.L e) :
    ∃ t ∈ R.P.J, ∀ u ∈ R.P.J,
      ‖R.P.prim e.l e.r u‖+‖R.P.prim e.r e.l u‖ ≤ R.δ*R.P.qAt e.l e.r t := by
  obtain ⟨t,ht,hw⟩ := R.G.shell_witness R.L he
  have hq : R.N^(-(1/3:ℝ)) ≤ (R.G.path e).q t := by
    have h := (R.G.path e).scale_lower t ht
    rw [Pair.scale,neg_div] at h
    exact h
  exact ⟨t,ht,R.sufficient s (R.cost.threshold hq R.q.β_le) hw (R.cost.shell hq)⟩

theorem incident (s : R.Stopped) (he : R.G.isolated R.L e) (h : ¬ R.P.tiny e) :
    R.P.Incident e.ne R.δ := by
  have h₁ := R.ready.arc.1
  have h₂ := R.ready.arc.2.1
  have hb : A.b = (A.n:ℝ)^R.q.κ := R.scale
  rw [← hb] at h₁ h₂
  obtain ⟨t,ht,hg⟩ := R.isolation s he
  exact ⟨R.init,h₁,h,s.incident e h,Real.rpow_nonneg R.nn.le _,h₂,t,ht,
    fun u hu => (norm_sub_le _ _).trans (hg u hu)⟩

end Trial

end
end NewtonI.Physical

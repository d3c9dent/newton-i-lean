import NewtonI.Cover.Weights

/-! Select the first admissible centre of the escaping envelope.
Closed sublevel sets follow by projection along a compact interval.
Adding the endpoint T defines the selection even away from the good
set and does not change the minimum when an envelope exists. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace Classical
open CoulombR3.Section1
namespace NewtonI.Cover.Family
open Tube Binary Pair Transfer
noncomputable section
set_option maxHeartbeats 1040000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 8192
variable (A : Family) {x : Two}

def accepted : Set (Two × A.I) :=
  {z | z.2.val = A.T} ∪ ⋂ u : A.I,
    {z | width (cutoff A.b) z.2.val u.val ^ 2 ≤ 32*‖A.D.y z.1 u.val‖^3}

lemma accepted_closed : IsClosed A.accepted := by
  apply IsClosed.union (isClosed_eq (continuous_subtypeVal.comp continuous_snd) continuous_const)
  apply isClosed_iInter
  intro u
  exact isClosed_le ((continuous_const.add
    (continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).abs).pow 2)
    (continuous_const.mul (((A.cy u.property).comp continuous_fst).norm.pow 3))

def window (x : Two) : Set ℝ :=
  Subtype.val '' {q : A.I | (x,q) ∈ A.accepted}

lemma least (x : Two) : ∃ t, IsLeast (A.window x) t := by
  have hc : IsClosed {q : A.I | (x,q) ∈ A.accepted} :=
    A.accepted_closed.preimage (continuous_const.prodMk continuous_id)
  have hn : A.T ∈ A.window x :=
    ⟨⟨A.T,right_mem_Icc.mpr A.D.B.hT.le⟩,Or.inl rfl,rfl⟩
  exact (hc.isCompact.image continuous_subtypeVal).exists_isLeast ⟨_,hn⟩

def pivot (x : Two) := (A.least x).choose
lemma least_pivot (x : Two) : IsLeast (A.window x) (A.pivot x) := (A.least x).choose_spec

lemma pivot_closed (r : ℝ) : IsClosed (A.pivot ⁻¹' Iic r) := by
  let C : Set (Two × A.I) := A.accepted ∩ {z | z.2.val ≤ r}
  have hc : IsClosed C := A.accepted_closed.inter
    (isClosed_le (continuous_subtypeVal.comp continuous_snd) continuous_const)
  have he : A.pivot ⁻¹' Iic r = Prod.fst '' C := by
    ext x
    constructor
    · intro hx
      obtain ⟨q,hq,he⟩ := (A.least_pivot x).1
      have h : A.pivot x ≤ r := hx
      exact ⟨(x,q),⟨hq,he.le.trans h⟩,rfl⟩
    · rintro ⟨⟨x,q⟩,⟨ha,hr⟩,rfl⟩
      exact ((A.least_pivot x).2 (show q.val ∈ A.window x from ⟨q,ha,rfl⟩)).trans hr
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hc

lemma pivot_meas : Measurable A.pivot :=
  measurable_of_Iic (fun r => (A.pivot_closed r).measurableSet)

theorem envelope (hx : x ∈ A.valid) (he : A.escape x) :
    Envelope A.T A.b (A.pivot x) (A.D.y x) := by
  obtain ⟨τ,hτ⟩ := (A.orbit hx).envelope_of_escapes A.D.B.hT A.short A.quadratic A.large
    (A.survives hx).r he
  have hw : τ ∈ A.window x :=
    ⟨⟨τ,hτ.time⟩,Or.inr (mem_iInter.mpr (fun u => hτ.rad _ u.property)),rfl⟩
  have hmin := (A.least_pivot x).2 hw
  obtain ⟨q,hq,hv⟩ := (A.least_pivot x).1
  rcases (show (x,q) ∈ A.accepted from hq) with heq|hgood
  · have h : q.val = A.T := heq
    have h' : A.pivot x = τ := le_antisymm hmin (hτ.time.2.trans (h.symm.trans hv).le)
    rwa [h']
  · rw [← hv]
    exact ⟨A.large,q.property,A.D.B.hT_le_one,fun u hu => mem_iInter.mp hgood ⟨u,hu⟩⟩

end
end NewtonI.Cover.Family

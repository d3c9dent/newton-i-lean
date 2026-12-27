import NewtonI.Probe.Clipping

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600

namespace Path
variable {B : NewtonBackground} {N : ℕ} {R C D : ℝ}
variable {P Q : Path B R} {Ω : Type*} [MeasurableSpace Ω] {S : NewtonSample B N Ω}
    {ω : Ω} {J G H : Set ℝ} {e : ℝ}

lemma test_sub {s h : ℝ} (a : IsTestInterval s h J) : J ⊆ Icc 0 s := by
  obtain ⟨l,r,hl,_,hr,_,rfl⟩ := a
  exact Icc_subset_Icc hl hr

lemma test_len {s h : ℝ} (a : IsTestInterval s h J) : volume.real J ≤ h := by
  obtain ⟨l,r,_,hlr,_,hh,rfl⟩ := a
  rwa [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hlr)]

theorem extension (hs : ω ∈ Support S) (h : Scaled B N R)
    (c : 0 ≤ C) (d : 0 ≤ D) (v : P.slow N) (cl : P.near Q)
    (p : P.single S ω D) (q : Q.single S ω D)
    (g : Q.grid S ω C G) (r : Rounded N P.s Q.s J G) :
    P.result S ω (bound B C D) J := by
  have hj : J ⊆ P.dom := test_sub r.test
  have hg : G ⊆ Q.dom := test_sub r.short
  have ha : Q.dom ⊆ P.dom := Icc_subset_Icc_right r.valid
  have ht := (timeGridStep_pos (le_of_lt h.size)).le
  apply transfer (H:=J ∩ G) (e:=2*gap N) c d hj hg _ (test_len r.test)
    (fun t x => (cl _ (hg x.2)).1.trans (by linarith [P.pos])) p q g
  refine ⟨h.size,h.positive,h.one,h.log,mul_nonneg (by norm_num) ht,h.fine,
    r.trim,fun _ => hj,fun _ => hg,?_,?_⟩
  · intro j t h'
    exact compare S hs h v cl j (hj h'.1) (hj h'.1) (hg h'.2) (by rwa [sub_self,abs_zero])
  · intro j t h'
    have hu := hg (r.clip t h')
    refine ⟨min t Q.s,r.clip t h',compare S hs h v cl j (hj h') (ha hu) hu ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rcases le_total t Q.s with hl|hl
    · rw [min_eq_left hl,sub_self]; exact ht
    · rw [min_eq_right hl]
      linarith only [(hj h').2,r.endpt]

/-- It suffices to control each net of representatives on the rounded
prefix and all grid windows contained in that prefix. -/
theorem all_closed (hs : ω ∈ Support S) (h : Scaled B N R)
    (c : 0 ≤ C) (d : 0 ≤ D) (v : P.slow N) (p : P.single S ω D)
    (h₀ : 0 ≤ P.s)
    (rep : ∀ j : Fin (slots N), Probe.grid N j ≤ P.s →
      ∃ Q : Path B R, Q.s = Probe.grid N j ∧ P.near Q ∧ Q.single S ω D ∧
        ∀ a b : Fin (slots N),
          IsTestInterval Q.s (2*probeH N) (Icc (Probe.grid N a) (Probe.grid N b)) →
          Q.grid S ω C (Icc (Probe.grid N a) (Probe.grid N b))) :
    pullWindow B P.X P.V (fun j t => S.Y j t ω) (fun j t => S.U j t ω)
      R P.s (bound B C D) := by
  have hn := h.size.le
  have he := P.length.trans B.hT_le_one
  obtain ⟨j,hj,hj'⟩ := endpoint (N:=N) hn h₀ he
  obtain ⟨Q,hQ,cl,q,g⟩ := rep j hj
  intro J ht
  obtain ⟨a,b,r⟩ := Probe.round hn h.short hj he hj' ht
  rw [← hQ] at r
  exact extension hs h c d v cl p q (g a b r.short) r

end Path

end
end NewtonI.Probe

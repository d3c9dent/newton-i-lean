import CoulombR3.Section3.CoordinatesSelect
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Exterior Repeat
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n}
  {K g R : ℕ} {α ε δ ζ d Z A β γ C c : ℝ} {ν : ℕ → ℝ}
  {B : ExtendedBackground} {p : LocalTestParams} {f : Sym2 (Fin n) → LocalEdge P}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}

def Complete (H : Full n) (F : Finset (Sym2 (Fin n))) :=
  ∀ e ∈ F, (∃ i ∈ e, i ∈ H.verts) → e ∈ H.edgeSet

lemma touch {e : Sym2 (Fin n)} (h : ¬e.IsDiag) (m : e ∉ H.edgeSet)
    (inc : ∃ i ∈ e, i ∈ H.verts) : touching29 H e := by
  obtain ⟨i,b,a⟩ := inc
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp b
  exact ⟨m,i,j,rfl,a,by simpa using h⟩

lemma outside_scale {e : Sym2 (Fin n)} (u : Twin P Q) (ne : ¬e.IsDiag)
    (out : ∀ i ∈ e, history P 0 i = history Q 0 i) :
    (labels u.size u.l.one e).initialScale = (labels u.size u.r.one e).initialScale := by
  let f := labels u.size u.l.one e
  let g := labels u.size u.r.one e
  obtain ⟨a,b⟩ := same_edge u.size u.l.one u.r.one ne
  have spec : s(f.left,f.right) = e := labels_spec u.size u.l.one e ne
  have x := out f.left (spec ▸ Sym2.mem_mk_left ..)
  have y := out f.right (spec ▸ Sym2.mem_mk_right ..)
  change (P.x f.left 0,P.v f.left 0) = (Q.x f.left 0,Q.v f.left 0) at x
  change (P.x f.right 0,P.v f.right 0) = (Q.x f.right 0,Q.v f.right 0) at y
  change P.qScale f.left f.right 0 = Q.qScale g.left g.right 0
  rw [← show f.left = g.left from a,← show f.right = g.right from b,
    GroupSystem.qScale,GroupSystem.qScale,GroupSystem.r,GroupSystem.r,
    GroupSystem.vRel,GroupSystem.vRel,(Prod.mk.inj x).1,(Prod.mk.inj x).2,
    (Prod.mk.inj y).1,(Prod.mk.inj y).2,u.l.size,u.r.size]

lemma fixed_F (T : Twin P Q)
    (outside : ∀ i ∉ H.verts, history P 0 i = history Q 0 i)
    (left : Complete H (Pins.actualF (labels T.size T.l.one) ν))
    (right : Complete H (Pins.actualF (labels T.size T.r.one) ν))
    (fixed : ∀ e ∈ H.edgeSet, e ∈ Pins.actualF (labels T.size T.l.one) ν ↔
      e ∈ Pins.actualF (labels T.size T.r.one) ν) :
    Pins.actualF (labels T.size T.l.one) ν = Pins.actualF (labels T.size T.r.one) ν := by
  ext e
  by_cases h : e ∈ H.edgeSet
  · exact fixed e h
  by_cases k : ∃ i ∈ e, i ∈ H.verts
  · exact iff_of_false (fun m => h (left _ m k)) (fun m => h (right _ m k))
  simp only [Pins.actualF,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases m : e.IsDiag
  · simp [m]
  have a := outside_scale T m fun i hi => outside i fun j => k ⟨i,hi,j⟩
  rw [a,T.l.size,T.r.size]

end
end CoulombR3.Section3.Coordinates

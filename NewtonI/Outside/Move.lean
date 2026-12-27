import NewtonI.Outside.Origin

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

open Words
variable {B Reg : Set (Sym2 V)} {W : FullWalk V n} {E : Edges V l}
variable {r : Rules V} {R M : ℕ} {H : (⊤ : SimpleGraph V).Subgraph}

namespace Scheme
variable (A : Scheme V) {ret : Bool} {z : ℝ≥0∞}

local notation "rk" => CoulombR3.Section3.exteriorRank

lemma depart (h : A.Valid) (p : A.Path ret E W z) (ho : W.verts 0 ∉ A.r.H.verts)
    (mv : A.move (W.verts 0) e j) :
    ∃ (m : ℕ) (Z : FullWalk V m), Trace A.B E Z ∧
      z * A.net.pay (W.verts 0) = A.gain^(Route.visits Z A.B).card ∧
      inbound Z A.r.reg A.B ∧ A.origin ret Z ∧
      Disjoint A.r.H.edgeSet Z.support.edgeSet ∧ Z.verts 0 ∉ A.r.H.verts ∧
      (∀ H, rk A.r.F (H ⊔ Z.support) ≤ rk A.r.F (H ⊔ W.support) + 2) ∧
      ∃ y, Z.verts 0 ≠ y ∧ e = s(Z.verts 0,y) ∧
        ((¬ A.linked (Z.verts 0) ∧ j = Z.verts 0) ∨ j = y) := by
  rcases mv.2 with ⟨hf,y,hn,he,hj⟩|⟨v,hv,ha,x,hx,ne,he⟩
  · refine ⟨_,W,p.trace,?_,p.inbound,p.origin,p.clear,ho,fun H => Nat.le_add_right _ 2,y,hn,he,?_⟩
    · simp [net,hf,p.price]
    exact hj.imp_left (fun hj => ⟨hf,hj⟩)
  have hl : A.linked (W.verts 0) := ⟨v,hv,ha⟩
  have hm := p.inbound.add v hv (decide (x=v)) (fun _ => p.poised hl)
  let Z := step W v hv (decide (x=v))
  have hz : Z.verts 0 = x := by rcases hx with rfl | rfl <;> simp [Z,step,hv]
  refine ⟨_,Z,p.trace.insert v hv _ ha,?_,hm,A.preserve p.origin ho _ _ _,
    A.clear_step p.clear (A.edge_outside ho) _ _,?_,
    fun H => step_rank _ H W _ _ _,j,by rwa [hz],by rwa [hz],Or.inr rfl⟩
  · unfold Z
    rw [visits_step,ite_eq_left ha,add_comm 1 (Route.visits W A.B).card,pow_succ]
    simp [net,hl,p.price]
  rw [hz]
  rcases hx with rfl|rfl
  · exact ho
  exact A.outside_pair h ho ha

lemma grow (h : A.Valid) (p : A.Path ret E W z) (ho : W.verts 0 ∉ A.r.H.verts)
    (mv : A.move (W.verts 0) e j) :
    ∃ (m : ℕ) (U : FullWalk V (m+1)), U.verts 0 = j ∧
      A.Path ret (Fin.cons e E : Edges V (l+1)) U (z * A.net.pay (W.verts 0)) ∧
      ∀ H, rk A.r.F (H ⊔ U.support) ≤ rk A.r.F (H ⊔ W.support) + 4 := by
  obtain ⟨m,Z,ht,hz,ha,hor,hcl,hou,hu,y,ne,he,hj⟩ := A.depart h p ho mv
  have hb : s(Z.verts 0,y) ∉ A.B := he ▸ mv.1
  obtain ⟨b,hb',hj'⟩ : ∃ b : Bool, (b=false → ¬ A.linked (Z.verts 0)) ∧
      (if b then y else Z.verts 0) = j := by
    rcases hj with ⟨hs,hh⟩|hh
    · exact ⟨false,fun _ => hs,hh.symm⟩
    exact ⟨true,by simp,hh.symm⟩
  refine ⟨m,step Z y ne b,?_,?_,?_⟩
  · simpa [step] using hj'
  · rw [he]
    exact A.real_step h ht hz ha ne hb b hb' (A.preserve hor hou _ _ _) hcl
      (A.edge_outside hou) (Or.inl hou)
  intro H
  have hs := step_rank A.r.F H Z y ne b
  exact hs.trans (Nat.add_le_add_right (hu H) 2)

end Scheme

end
end NewtonI.Outside

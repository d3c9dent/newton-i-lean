import CoulombR3.Section3.CoordinatesLoop
import CoulombR3.Section3.MomentTheorem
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


open Sync Reduction.Blocks PinMoment
variable {P Q : GroupSystem n} {V : Set (Fin n)}
abbrev duration (P Q : GroupSystem n) := min P.t₁ Q.t₁
structure Twin (P Q : GroupSystem n) : Prop where
  size : 3 ≤ n
  l : Physical P
  r : Physical Q

namespace Twin
variable (T : Twin P Q)

include T in
lemma ha : 0 ≤ duration P Q := le_min T.l.nn T.r.nn
include T in
lemma copies : Copies P Q := ⟨T.l.zero,T.r.zero,T.l.size,T.r.size⟩

def net : Path (duration P Q) (Network n) := by
  refine ⟨fun t => bonds (history P t) (history Q t),?_⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (bonds_cont T.l.positive (T.l.history_ok (PinMoment.left t.property))
    (T.r.history_ok (PinMoment.right t.property))).comp
    (f:=fun s : Seg (duration P Q) => (history P s,history Q s))
    (((T.l.continuous.mono PinMoment.left).domRestrict.continuousAt).prodMk
      (T.r.continuous.mono PinMoment.right).domRestrict.continuousAt)

def block (i j : Fin n) : Path (duration P Q) (Op R3) :=
  ⟨fun t => T.net t i j,by fun_prop⟩

lemma block_symm (i j : Fin n) : T.block i j = T.block j i := by
  ext t : 1
  by_cases e : i = j
  · rw [e]
  simp only [block,net,ContinuousMap.coe_mk,bonds,ite_eq_right e,ite_eq_right (Ne.symm e)]
  have e' (x : State n) : diff x j i = -diff x i j := (neg_sub ..).symm
  rw [e',e',secantMat_neg]

lemma full : coeff (duration P Q) T.l.positive T.l.initial T.r.initial =
    (⟨fun t => system (T.net t),system_cont.comp T.net.continuous⟩ :
      Path (duration P Q) (Op (State n))) := by
  ext t : 1
  rw [coeff_val,← T.l.realized (PinMoment.left t.property),← T.r.realized (PinMoment.right t.property)]
  rfl

def K (i : Sym2 (Fin n)) := sec (labels T.size T.l.one i) (labels T.size T.r.one i)

lemma norm_edge (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (i j : Fin n) (ne : i ≠ j) (t : ℝ) :
    Repeat.radius (labels hn hc s(i,j)) t = ‖diff (history P t) i j‖ := by
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i,j) (by simpa using ne)) with ⟨a,b⟩|⟨a,b⟩
  · unfold Repeat.radius GroupSystem.r; rw [a,b]; rfl
  · unfold Repeat.radius GroupSystem.r; rw [a,b,norm_sub_rev]; rfl

lemma dominates (i j : Fin n) (ne : i ≠ j) : Dominates (T.block i j) (T.K s(i,j)) := by
  refine ⟨T.copies.cont _ _,fun t => ?_⟩
  rw [K,sec,norm_edge _ _ _ _ ne,norm_edge _ _ _ _ ne]
  exact bonds_bound T.l.positive (T.l.history_ok (PinMoment.left t.property))
    (T.r.history_ok (PinMoment.right t.property)) i j ne

def term (e : Sym2 V) : Force (duration P Q) V :=
  pair (ends e).1 (ends e).2 (T.block (ends e).1 (ends e).2)

lemma term_mk (p q : V) : T.term s(p,q) = pair p q (T.block p q) := by
  unfold term
  rcases Sym2.eq_iff.mp (ends_eq s(p,q)) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,T.block_symm]
  funext i
  ext t x : 2
  change pair q p (T.block p q) i t x = pair p q (T.block p q) i t x
  rw [pair_val,pair_val]
  have h : diff x q p = -diff x p q := (neg_sub ..).symm
  rw [h,map_neg]
  split_ifs <;> abel

lemma term_acc (e : Sym2 V) : Accelerations (T.term e) := pair_acc _ _ _

end Twin

end
end CoulombR3.Section3.Coordinates

import CoulombR3.Section3.RestoreSmall
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks
open Coordinates.Range
variable {c : Scene H} {η : ℝ} {e : w.Tiny ε} {x y z : H.verts} {j₁ : Sym2 H.verts}
  {s₀ u₀ : ℝ}

def Held (P Q : GroupSystem n) (H : Full n) (Y : ℝ) :=
  ∀ x : H.verts, Stays P Q x.val Y

lemma chord_cost (T : Twin P Q) (a : 0 ≤ Y) (h : Held P Q H Y)
    (m : H.Adj x y) {I : Finset (Sym2 H.verts)}
    (l : loopSet H.coe I) (mem : s(x,y) ∈ I) (t : Pins.Times n)
    (pin0 : ∀ p q : H.verts, s(p,q) ∈ I.erase s(x,y) →
      pin (t s(p.val,q.val)) ∈ common P Q ∧ dy P Q p.val q.val (pin (t s(p.val,q.val))) = 0)
    (amt : pathIntegral t H T.size T.l.one T.r.one I s(x,y) ≤ drag v n) :
    mild P Q x.val y.val η v Y := by
  let V := I.erase s(x,y)
  let τ := fun f => pin (t (embedEdge H f))
  let K := T.K s(x.val,y.val)
  let w := fun r => ∑ f ∈ V, |r-τ f| * K r
  have k : ContinuousOn K (common P Q) := K_cont T _
  have gi : IntegrableOn w (common P Q) := by
    have wc : ContinuousOn w (common P Q) := by
      unfold w
      apply continuousOn_finsetSum
      intro i _
      exact (continuousOn_id.sub continuousOn_const).abs.mul k
    exact wc.integrableOn_compact isCompact_Icc
  have q : 2*Y * (∫ r in common P Q, w r) ≤ 8*Y*drag v n := by
    change (∫ r in common P Q, w r) ≤ drag v n at amt
    have dn : 0 ≤ drag v n := by unfold drag; positivity
    linarith only [mul_le_mul_of_nonneg_left amt a,mul_nonneg a dn]
  rw [← integral_const_mul] at q
  refine small_norm (x:=x) (y:=y) T a (le_trans ?_ q)
  apply setIntegral_mono_on ((kick_cont T _ _).norm.integrableOn_compact isCompact_Icc)
    (gi.const_mul _) measurableSet_Icc
  intro u hu
  have r : ‖dy P Q x.val y.val u‖ ≤ ∑ f ∈ V, 2*Y*|u-τ f| := by
    refine le_trans (loop_sum l mem (fun i : H.verts => dx P Q i.val u) (fun f => 2*Y*|u-τ f|)
      (fun _ => by positivity) (fun p q f => (h p).pin T (h q)
        (pin0 p q (by simpa using f)).1 (pin0 p q (by simpa using f)).2 hu)) ?_
    exact le_of_eq (Finset.sum_congr (by ext; simp [V]) (fun _ _ => rfl))
  apply (kick_le T m.ne hu).trans
  apply (mul_le_mul_of_nonneg_left r (K_nonneg T _ hu)).trans
  unfold w
  rw [Finset.mul_sum,Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by unfold K; ring)

end
end CoulombR3.Section3.Restoration

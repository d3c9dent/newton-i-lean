import CoulombR3.Section3.StopDeficit
import CoulombR3.Section3.StopPairTest
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal Repeat PrefixMass
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : X → GroupSystem n} {B : ExtendedBackground} {A D₀ Z : ℝ}
    {p : LocalTestParams} {r : Coordinates.Range}
    {e : (x : X) → LocalEdge (P x)} {t : X → ℝ} {j : Sym2 (Fin n)}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

def near (a : Pairs n) := Finset.univ.filter (meet a)
lemma incident {Q : GroupSystem n} (c : Q.cls = fun _ => 0) (a : Pairs n)
    (f : LocalEdge Q → ℝ) :
    ∑ e ∈ (asEdge c a).neighbors, f e = ∑ b ∈ near a, f (asEdge c b) := by
  symm
  apply Finset.sum_bij (fun i _ => asEdge c i)
  · intro i m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(meet_iff c a i).mp (Finset.mem_filter.mp m).2⟩
  · intro i _ j _ u
    exact Subtype.ext (congrArg (fun e : LocalEdge Q => e.val) u)
  · intro e m
    let b : Pairs n := ⟨e.val,e.property.1⟩
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(meet_iff c a b).mpr
      (Finset.mem_filter.mp m).2⟩,rfl⟩
  exact fun _ _ => rfl

namespace Family
variable (h : Family B A P)
include h
lemma deficitB (p : LocalTestParams) (c : ∀ x, (P x).cls = fun _ => 0)
    (a : Pairs n) (mt : Measurable t) (v : ∀ x, t x ∈ Icc 0 B.T)
    {y : X → ℝ} (my : Measurable y) :
    Measurable fun x => deficit B p A (asEdge (c x) a) (t x) (y x) := by
  let E x := Icc (y x) (y x + (P x).N^(-p.nu))
  have m : MeasurableSet {z : X × ℝ | z.2 ∈ E z.1} :=
    (measurableSet_le (my.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((my.add (h.number.pow_const _)).comp measurable_fst))
  have w : MeasurableSet {z : X × ℝ | z.2 ∈ E z.1 ∩ Ioi (0:ℝ)} :=
    m.inter (measurable_snd (measurableSet_Ioi (a:=(0:ℝ))))
  have m₁ := (h.wt (fixed_pair c a) (E:=E) m).read t mt v
  have m₂ (b) := (h.d (fixed_pair c b) (E:=fun x => E x ∩ Ioi 0) w).read t mt v
  unfold deficit; dsimp only
  simp_rw [incident]
  exact (((h.number.pow_const (1-4*p.chi)).mul
    ((h.scale_init (fixed_pair c a)).pow_const (2:ℕ))).sub m₁).max
    ((h.number.pow_const (-10*p.chi)).sub ((near a).measurable_sum fun b _ => m₂ b))

lemma low (p : LocalTestParams) (c : ∀ x, (P x).cls = fun _ => 0) (a : Pairs n) :
    Gauge B.T fun x => least B p A (asEdge (c x) a) :=
  ⟨fun x => ((h.track x).cont_least _ _).continuousOn,
    fun t m v => minValue_meas measurable_const measurable_const (f:=fun x =>
      deficit B p A (asEdge (c x) a) (t x)) (fun _ => domain B)
        (fun x => (h.track x).cont_a _ _ _) (fun _ u _ => h.deficitB p c a m v u)⟩

end Family

end
end CoulombR3.Section3.Stop

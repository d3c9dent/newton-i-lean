import NewtonI.Single.Clocks

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

variable {data : RoughFieldData B.Tbar B.T}
  {c : Certified B data n} {j : Desk q x}
  {E : Set (H.verts → RoughPin)} {f : {v // ¬free v} → RoughPin}
  {v₁ v₂ v₃ : H.verts} {K : ℝ≥0∞}

def Far (a : H.verts) (s : Desk.Tape H) (t : ℝ) :=
  spanN n ≤ |t - (s.1 a).1|

def Before (a i : H.verts) (s : Desk.Tape H) (t : ℝ) :=
  roughDelta n ≤ |(s.1 a).1-(s.1 i).1| ∧ |t-(s.1 a).1| ≤ spanN n

lemma far_witness (a : H.verts) : RoughWitness (Far a) := by
  unfold Far
  refine RoughWitness.le (fun _ => measurable_const) (fun _ => continuous_const)
    (fun t => ?_) (fun _ => (continuous_id.sub continuous_const).abs)
  exact (measurable_const.sub ((measurable_pi_apply a).comp measurable_fst).fst).abs

lemma before_witness (a i : H.verts) : RoughWitness (Before a i) := by
  have m (v : H.verts) : Measurable fun p : Desk.Tape H => (p.1 v).1 :=
    ((measurable_pi_apply v).comp measurable_fst).fst
  unfold Before
  refine RoughWitness.conj (RoughWitness.le (fun _ => measurable_const) (fun _ => continuous_const)
    (fun _ => ((m a).sub (m i)).abs) (fun _ => continuous_const)) ?_
  exact RoughWitness.le (fun _ => (measurable_const.sub (m a)).abs)
    (fun _ => (continuous_id.sub continuous_const).abs)
    (fun _ => measurable_const) (fun _ => continuous_const)

def launch (B : Kit) (j : Desk q x) (L : RoughSpatialField) (z : PhasePoint)
    (a b : H.verts) (P : Desk.Tape H → ℝ → Prop) :=
  {p | j.globalAt B L z p ∧ ∃ t ∈ Icc 0 B.T,
    j.gap B L a b (p,z) t ≤ B.C * brush n ∧ P (p,z) t}

lemma launch_m {P : Desk.Tape H → ℝ → Prop} (h : RoughWitness P) :
    MeasurableSet (launch B j L z₃ a₁ b₁ P) := by
  have m : Measurable fun p : H.verts → RoughPin => (p,z₃) :=
    measurable_id.prodMk measurable_const
  exact m ((j.global_m B L).inter (j.joint_m B L a₁ b₁ (B.C*brush n) h))

def Outside (j : Desk q x) (a b : H.verts) :=
  a ∉ (treePath q.tree j.tree x b).support

lemma terminal_fee (c : Certified B data n) (law : ProductLaw B x μ)
    (fv : free a₁) (h : Plain j a₁) (ho : Outside j a₁ b₁) :
    charge μ f (launch B j data.field z₃ a₁ b₁ (Far a₁)) ≤ toll B q := by
  let := law.finite
  obtain ⟨m,prob,dom⟩ := (law.pins _ h.1).dom
  have ht := tolerance c
  have g := rough_ordinary_case q.tree j.tree x (pulses B j.tree x j.marks) B.zero
    (fun _ => z₃) (w:=a₁) data.short (down_pos j.tree h.1) ho (h.static B)
    ht.1 ht.2 B.pos.le B.radius (launch_m (B:=B) (j:=j) (L:=data.field) (z₃:=z₃) (a₁:=a₁)
      (b₁:=b₁) (far_witness a₁)) μ m dom free fv f
  refine le_trans (g (fun p r t ht => ⟨(r.1 a₁).2.2 t ht,(r.1 b₁).2.2 t ht⟩)
    (Or.inl ⟨rfl,?_⟩)) (mul_le_mul' (hit_fee c) (residue j.tree law ⟨a₁,fv⟩))
  intro p r
  obtain ⟨t,s,e,u⟩ := r.2
  exact ⟨t,s,u,e⟩

lemma earlier_fee (c : Certified B data n) (law : ProductLaw B x μ)
    (fv : free v₁) (h : Plain j v₁) (ho : Outside j v₁ b₁)
    {hw} (a : treeParent q.tree j.tree x a₁ hw = v₁) :
    charge μ f (launch B j data.field z₃ a₁ b₁ (Before a₁ v₁)) ≤ toll B q := by
  let := law.finite
  obtain ⟨m,prob,dom⟩ := (law.pins _ h.1).dom
  have ht := tolerance c
  have g := rough_ordinary_case q.tree j.tree x (pulses B j.tree x j.marks) B.zero
    (fun _ => z₃) (w:=a₁) data.short (down_pos j.tree h.1) ho (h.static B)
    ht.1 ht.2 B.pos.le B.radius (launch_m (B:=B) (j:=j) (L:=data.field) (z₃:=z₃) (a₁:=a₁)
      (b₁:=b₁) (before_witness a₁ v₁)) μ m dom free fv f
  refine le_trans (g (fun p r t ht => ⟨(r.1 a₁).2.2 t ht,(r.1 b₁).2.2 t ht⟩)
    (Or.inr (Or.inl ⟨hw,a,?_⟩))) (mul_le_mul' (hit_fee c) (residue j.tree law ⟨v₁,fv⟩))
  intro p r
  obtain ⟨t,s,e,u⟩ := r.2
  have z := successor_clock c u.1 u.2
  exact ⟨(r.1 a₁).1.1,t,s,z.1,e,Or.inr z.2⟩

end
end NewtonI.Coarse.Single


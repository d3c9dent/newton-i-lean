import NewtonI.Coarse.Pass

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

structure Room (B : Kit) (n : ℕ) : Prop where
  radius : B.R ≤ Rough.cap n
  budget : B.C ≤ Rough.cap n
  density : B.D ≤ Rough.cap n
  mass : B.M ≤ Rough.cap n

theorem ticket (data : RoughFieldData B.Tbar B.T)
    (h : Rough.Fits data n) (r : Room B n) : Pass B data.field n := by
  have h := Rough.edges.{0} B.mass data B.radius B.pos B.density
    (by norm_num : (0:ℝ) ≤ 0) h r.radius r.budget
    (by simpa using r.density) r.mass
  obtain ⟨one,many⟩ := h
  constructor
  · intro H q tree x σ free dec a b u p s₁ μ law z fixed
    let := law.finite
    obtain ⟨m,pr,dom⟩ := law.density tree
    let := pr
    have dm : ∀ y, 0 < q.tree.dist x y → μ y ≤
        ENNReal.ofReal (B.D) •
        FreePin.ref B.Tbar B.T (B.R) (m y) := by
      exact dom
    have test : Long tree free a b ∨
        ((∀ y, roughPathPin q.tree tree x s(a,b) y → free y) ∧
        (chordCycleLen q.tree s(a,b) ≤ 300 → roughOneHard q.tree tree x (flags σ) s(a,b))) := by
      by_cases l : Long tree free a b
      · exact .inl l
      exact .inr ⟨p.2.2.resolve_left l,fun e => s₁.2 _ _ ⟨rfl,rfl⟩ ⟨l,e⟩⟩
    have k := one q.tree tree x a b p.1 p.2.1 free fixed u (flags σ)
      (fun e f => s₁.1 e f) (fun _ => B.U.force)
      (fun _ p => (B.U.force_int p).integrableOn) (fun _ => B.U.force_meas)
      z μ m law.mass (by rw [Real.rpow_zero,mul_one]; exact dm) (safe B tree x σ) (safe_m B tree x σ)
      (fun _ => B.U.speed) (fun _ => B.U.speed_meas) (power_support B tree x σ)
      (fun l y a g => law.inv tree σ l y a g) (power_pin B tree x σ)
      (by
        have w := power_kick B tree x σ
        unfold Predict.width at w
        rw [neg_div] at w
        exact w) (fun _ _ _ g z _ _ => B.U.force_spin (Rotation.matrix g) (Kick.rn g) z)
      test
    unfold cost
    rw [Nat.cast_one,mul_one]
    refine le_trans (measure_mono ?_) k.2
    intro y m₁
    change _ ∈ (singleDesk tree x σ free a b).event B data.field z at m₁
    have t := m₁.2 a b ⟨rfl,rfl⟩
    exact ⟨m₁.1,t.1,fun h j => t.2 ⟨h,j⟩⟩
  intro H q tree x σ r M₀ J p s₁ μ law z
  obtain ⟨r₁,c,P,f,hp⟩ := p
  let := law.finite
  obtain ⟨m,pr,dom⟩ := law.density tree
  let := pr
  have dm : ∀ y, 0 < q.tree.dist x y → μ y ≤
      ENNReal.ofReal (B.D) •
      FreePin.ref B.Tbar B.T (B.R) (m y) := by
    exact dom
  have k := many q.tree tree x P r₁ f J hp c (flags σ)
      (fun e f => s₁.1 e f) (fun _ => B.U.force)
      (fun _ p => (B.U.force_int p).integrableOn) (fun _ => B.U.force_meas)
      z μ m law.mass (by rw [Real.rpow_zero,mul_one]; exact dm) (safe B tree x σ) (safe_m B tree x σ)
      (fun _ => B.U.speed) (fun _ => B.U.speed_meas) (power_support B tree x σ)
      (fun l y a g => law.inv tree σ l y a g) (power_pin B tree x σ)
      (by
        have w := power_kick B tree x σ
        unfold Predict.width at w
        rw [neg_div] at w
        exact w) (fun _ _ _ g z _ _ => B.U.force_spin (Rotation.matrix g) (Kick.rn g) z)
      (fun a b m s => s₁.2 a b m s)
  exact k.2

end
end NewtonI.Coarse


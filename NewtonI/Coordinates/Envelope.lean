import NewtonI.Coordinates.Trim
import NewtonI.Coordinates.Continuous
import NewtonI.Coordinates.Faces

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

/-! Countable coding of the exterior. The set of states admitting a trial
may be arbitrary. Close each code class, keep it inside its own fibre,
and intersect with the open regularity domain. No summation over codes
is used in the volume estimate. -/
variable {W : Set (Fin n)} {ι : Type} {L : Layout W} {U : Set (State n)}
  {g : State n → ι}

def CodedSecants (L : Layout W) (g : State n → ι) (U : Set (State n)) (hn : 0 < (n:ℝ)) :=
  ∀ x ∈ U, ∀ y ∈ U, g x = g y →
    ∃ a : ℝ, ∃ ha : 0 ≤ a, ∃ hx : x ∈ domain a, ∃ hy : y ∈ domain a,
      L.Fits a ∧ 1/2 ≤ |(L.matrix ha (coeff a hn hx hy)).det|

def envelope (L : Layout W) (g : State n → ι) (U : Set (State n)) :=
  domain (n:=n) (horizon L) ∩ {x | x ∈ closure (U ∩ g ⁻¹' {g x})}

lemma envelope_meas [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (L : Layout W) (U : Set (State n)) (hn : 0 < (n:ℝ)) (mg : Measurable g) :
    MeasurableSet (envelope L g U) := by
  have eq : {x | x ∈ closure (U ∩ g ⁻¹' {g x})} =
      ⋃ i : ι, g ⁻¹' {i} ∩ closure (U ∩ g ⁻¹' {i}) := by
    ext x
    simp
  unfold envelope
  rw [eq]
  exact (open_domain (by exact_mod_cast hn) (horizon_pos L)).measurableSet.inter
    (MeasurableSet.iUnion fun i => (mg (measurableSet_singleton i)).inter isClosed_closure.measurableSet)

variable {hn : 0 < (n:ℝ)}

lemma CodedSecants.subset (h : CodedSecants L g U hn) : U ⊆ envelope L g U := by
  intro x hx
  obtain ⟨a,ha,u,_,f,_⟩ := h x hx x hx rfl
  exact ⟨domain_anti (horizon_le ha f) u,subset_closure ⟨hx,rfl⟩⟩

lemma CodedSecants.fixed (h : CodedSecants L g U hn)
    {x y : State n} (hx : x ∈ U) (hy : y ∈ U) (e : g x = g y) :
    1/2 ≤ twodet L (horizon_pos L) hn (x,y) := by
  obtain ⟨a,ha,u,v,f,w⟩ := h x hx y hy e
  have le := horizon_le ha f
  have b : (x,y) ∈ domain (horizon L) ×ˢ domain (horizon L) :=
    ⟨domain_anti le u,domain_anti le v⟩
  rw [twodet,relMap,dite_eq_left b,trim_det L _ ha le (horizon_fits L) _ _ _ u v]
  exact w

theorem CodedSecants.enlarge (h : CodedSecants L g U hn) :
    CodedSecants L g (envelope L g U) hn := by
  intro x hx y hy e
  let D := U ∩ g ⁻¹' {g x}
  have c : (x,y) ∈ closure (D ×ˢ D) := by
    rw [closure_prod_eq]
    refine ⟨hx.2,?_⟩
    unfold D
    rw [e]
    exact hy.2
  have sub : D ×ˢ D ⊆ domain (horizon L) ×ˢ domain (horizon L) :=
    fun _ hz => ⟨(h.subset hz.1.1).1,(h.subset hz.2.1).1⟩
  have mem : (x,y) ∈ domain (horizon L) ×ˢ domain (horizon L) := ⟨hx.1,hy.1⟩
  have r := (twodet_cont L (horizon_pos L) hn (x,y) mem).mono sub
  have ge := r.mem_closure (t:=Ici (1/2)) c (fun z hz =>
    h.fixed hz.1.1 hz.2.1 (Eq.trans (show g z.1 = g x from hz.1.2)
      (show g z.2 = g x from hz.2.2).symm))
  rw [isClosed_Ici.closure_eq,mem_Ici,twodet,relMap,dite_eq_left mem] at ge
  exact ⟨_,horizon_pos L,hx.1,hy.1,horizon_fits L,ge⟩

theorem CodedSecants.invertible (h : CodedSecants L g U hn)
    (stable : ∀ x y, (∀ i ∉ W, x i = y i) → g x = g y)
    (b : State n) :
    InvertibleOn (measure L b) (fill b ⁻¹' envelope L g U) := by
  apply linear_reduction L hn
  intro x hx y hy
  exact h.enlarge _ hx _ hy (stable _ _ fun i hi => by rw [fill_out _ _ hi,fill_out _ _ hi])
end
end NewtonI.Coordinates

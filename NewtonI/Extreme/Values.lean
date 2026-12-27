import NewtonI.Extreme.Radius

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Extreme
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)
open SimpleGraph
open Physical.Prefix
open NewtonI.Descent (Band bands depth speed Class price tile wheels tick)
open NewtonI.Run (Draw)
variable {r z Qm ρ ξ : ℝ} {e : Physical.Edge A.n}
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open NewtonI.Descent (visit_outer visited union_price deep_cost banded)
variable {F : NewtonBackground} {v : Band}

variable {x : State n}

/-- Both observables use the unmodified particle motion. We only use them on
the surviving domain, with at least two labels. -/
def gaps (T : ℝ) (x : State n) :=
  {r : ℝ | ∃ i j, i ≠ j ∧ ∃ t ∈ Icc 0 T, ‖diff (evolve t x) i j‖ = r}
def speeds (T : ℝ) (x : State n) :=
  {v : ℝ | ∃ i, ∃ t ∈ Icc 0 T, ‖(evolve t x i).2‖ = v}

def pmin (T : ℝ) (x : State n) := sInf (gaps T x)
def vmax (T : ℝ) (x : State n) := sSup (speeds T x)
def inverse (T : ℝ) (x : State n) := ((n:ℝ) * pmin T x)⁻¹

lemma gaps_union (T : ℝ) (x : State n) :
    gaps T x = ⋃ i : Fin n, ⋃ j : Fin n, ⋃ _ : i ≠ j,
      (fun t => ‖diff (evolve t x) i j‖) '' Icc 0 T := by
  ext r; simp [gaps,mem_image,and_assoc]

lemma speeds_union (T : ℝ) (x : State n) :
    speeds T x = ⋃ i : Fin n, (fun t => ‖(evolve t x i).2‖) '' Icc 0 T := by
  ext r; simp [speeds,mem_image]

lemma compact_gaps (hn : 0 < n) (h : x ∈ domain T) : IsCompact (gaps T x) := by
  have c (i) : ContinuousOn (fun t => (evolve t x i).1) (Icc 0 T) :=
    ((continuous_apply i).comp_continuousOn h.choose_spec.cont).fst.congr
      (fun _ ht => by rw [h.choose_spec.evolve_eq hn ht];rfl)
  rw [gaps_union]
  apply isCompact_iUnion
  intro i
  apply isCompact_iUnion
  intro j
  apply isCompact_iUnion
  intro _
  exact isCompact_Icc.image_of_continuousOn ((c i).sub (c j)).norm

lemma compact_speeds (hn : 0 < n) (h : x ∈ domain T) : IsCompact (speeds T x) := by
  have c (i) : ContinuousOn (fun t => (evolve t x i).2) (Icc 0 T) :=
    ((continuous_apply i).comp_continuousOn h.choose_spec.cont).snd.congr
      (fun _ ht => by rw [h.choose_spec.evolve_eq hn ht];rfl)
  rw [speeds_union]
  exact isCompact_iUnion (fun i => isCompact_Icc.image_of_continuousOn (c i).norm)

lemma minimum (hn : 2 ≤ n) (ht : 0 ≤ T) (h : x ∈ domain T) : pmin T x ∈ gaps T x := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  exact (compact_gaps (by omega) h).sInf_mem
    ⟨_,i,j,fun e => zero_ne_one (congrArg Fin.val e),0,⟨le_rfl,ht⟩,rfl⟩

lemma maximum (hn : 0 < n) (ht : 0 ≤ T) (h : x ∈ domain T) : vmax T x ∈ speeds T x :=
  (compact_speeds hn h).sSup_mem ⟨_,⟨0,hn⟩,0,⟨le_rfl,ht⟩,rfl⟩

lemma pmin_pos (hn : 2 ≤ n) (ht : 0 ≤ T) (h : x ∈ domain T) : 0 < pmin T x := by
  obtain ⟨i,j,u,t,a,e⟩ := minimum hn ht h
  rw [← e,h.choose_spec.evolve_eq (by omega) a]
  exact h.choose_spec.apart t a i j u

lemma vmax_nn (hn : 0 < n) (ht : 0 ≤ T) (h : x ∈ domain T) : 0 ≤ vmax T x := by
  obtain ⟨i,t,_,e⟩ := maximum hn ht h
  exact (norm_nonneg _).trans_eq e


end
end NewtonI.Extreme

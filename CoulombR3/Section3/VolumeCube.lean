import CoulombR3.Section3.CoordinatesLayout
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Type} [Fintype V] {s : ℝ}

abbrev Cell := (Fin 3 → ℤ) × (Fin 3 → ℤ)
def tile (s : ℝ) (x : R3) : Fin 3 → ℤ := fun i => ⌊x i / s⌋
def centre (s : ℝ) (m : Fin 3 → ℤ) : R3 :=
  WithLp.toLp 2 (fun i => ((m i:ℝ)+1/2)*s)
def cell (s : ℝ) (x : PhasePoint) : Cell := (tile s x.1,tile s x.2)
def cube (s : ℝ) (m : V → Cell) : Set (Phases V) := {x | ∀ i, cell s (x i) = m i}

lemma measurable_tile (s : ℝ) : Measurable (tile s) := by
  apply Measurable.of_eval
  intro i
  exact (((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable).div_const s).floor

lemma measurable_cell (s : ℝ) : Measurable (cell s) :=
  ((measurable_tile s).comp measurable_fst).prodMk ((measurable_tile s).comp measurable_snd)

lemma cubes (s : ℝ) (m : V → Cell) : MeasurableSet (cube s m) := by
  rw [cube,ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun ((measurable_cell s).comp (measurable_pi_apply i)) measurable_const

omit [Fintype V] in
lemma distinct_cubes (s : ℝ) : Pairwise (Disjoint on (cube (V:=V) s)) := by
  intro m l h
  exact disjoint_left.mpr fun _ a b => h (funext fun i => (a i).symm.trans (b i))

lemma tile_inner (p : 0 < s) (m : Fin 3 → ℤ) (x : R3)
    (d : ‖x - centre s m‖ ≤ s/4) : tile s x = m := by
  ext i
  have q := (PiLp.norm_apply_le (x-centre s m) i).trans d
  change ‖x i - ((m i:ℝ)+1/2)*s‖ ≤ s/4 at q
  rw [Real.norm_eq_abs,abs_le] at q
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ p).mpr (by linarith),(div_lt_iff₀ p).mpr (by linarith)⟩

def middle (s : ℝ) (m : V → Cell) : Phases V := fun i =>
  (centre s (m i).1,centre s (m i).2)

theorem ball_in_cube (p : 0 < s) (m : V → Cell) :
    Metric.closedBall (middle s m) (s/4) ⊆ cube s m := by
  intro x h i
  rw [Metric.mem_closedBall,dist_eq_norm] at h
  have a := (norm_le_pi_norm (x - middle s m) i).trans h
  rw [Prod.norm_def,max_le_iff] at a
  exact Prod.ext (tile_inner p _ _ a.1) (tile_inner p _ _ a.2)

lemma tile_near (p : 0 < s) {x y : R3} (a : tile s x = tile s y) : ‖x-y‖ ≤ 2*s := by
  have q (i : Fin 3) : ‖(x-y) i‖ ^ 2 ≤ s ^ 2 := by
    have e : ⌊x i / s⌋ = ⌊y i / s⌋ := congrFun a i
    have b := Int.floor_eq_iff.mp e
    have c := Int.floor_eq_iff.mp (rfl : ⌊y i / s⌋ = ⌊y i / s⌋)
    have u := fun (z : ℝ) (r : z/s < (⌊y i/s⌋:ℝ)+1) => (div_lt_iff₀ p).mp r
    have l := fun (z : ℝ) (r : (⌊y i/s⌋:ℝ) ≤ z/s) => (le_div_iff₀ p).mp r
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [Real.norm_eq_abs,abs_le]
    change -s ≤ x i - y i ∧ x i - y i ≤ s
    constructor <;> linarith [l _ b.1,u _ b.2,l _ c.1,u _ c.2]
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => q i)
  rw [← PiLp.norm_sq_eq_of_L2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  norm_num at z
  nlinarith

lemma cell_near (p : 0 < s) {x y : PhasePoint} (e : cell s x = cell s y) :
    ‖x-y‖ ≤ 2*s := by
  rw [Prod.norm_def]
  exact max_le (tile_near p (congrArg Prod.fst e)) (tile_near p (congrArg Prod.snd e))

end
end CoulombR3.Section3.TreeVolume

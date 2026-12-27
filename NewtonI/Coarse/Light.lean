import NewtonI.Coarse.Attach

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

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

open Physical.Mask Physical.Prefix
def threshold (N : ℝ) := N^(7/10:ℝ)
def Hard (P : Trial A) (i j : Fin A.n) := threshold P.N < P.w i j
def slip (N : ℝ) := N^(-(1:ℝ)/8)
def discrepancy (P : Trial A) (i : Fin A.n) (f : ℝ → R3) (t : ℝ) :=
  Restore.dev P i t - ∫ u in (0:ℝ)..t, f u

lemma hard_swap (P : Trial A) (i j : Fin A.n) : Hard P i j ↔ Hard P j i := by
  unfold Hard Trial.w
  rw [Mask.symmetric]

lemma hard_ne (h : Hard P i i₀) : i ≠ i₀ := by
  rintro rfl
  have b : 0 < threshold P.N := Real.rpow_pos_of_pos P.nn _
  simp [Hard,Trial.w,Mask.weight,b.not_gt] at h

lemma bounded_row (b : P.Stopped) (ht : t ∈ P.P.J)
    (l : ∀ k, i ≠ k → ¬ Hard P i k) :
    ‖Restore.dev P i t‖ ≤ P.M + (P.q.K:ℝ)*Prefix.charge P.N A.b (threshold P.N) := by
  let σ := Mask.ξ P.G.w P.F i
  have s := P.mask b
  have eq : Restore.dev P i t = P.P.smooth i σ t + ∑ k ∈ Mask.kept P.G.w P.F i,
      σ k • P.P.push i k t := by
    have e : ∑ k ∈ Mask.kept P.G.w P.F i, σ k • P.P.push i k t =
        ∑ k, σ k • P.P.push i k t := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro k _ h
      by_cases u : i=k
      · rw [←u,P.P.push_self,smul_zero]
      have q : P.w i k ≤ P.F / 2 := le_of_not_ge fun z => h ((mem_kept _).mpr ⟨u,z⟩)
      rw [show σ k = 0 from Mask.low _ s.threshold q,zero_smul]
    rw [e,P.P.smooth_eq _ _ ht,Restore.dev,P.P.vel_eq _ ht]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add (s.smooth i _ ht) ((norm_sum_le ..).trans ?_))
  have k := Mask.degree _ s.stars s.threshold s.large i
  calc
    _ ≤ ∑ _ ∈ Mask.kept P.G.w P.F i, Prefix.charge P.N A.b (threshold P.N) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have a := ((mem_kept _).mp hj).1
      rw [norm_smul,Real.norm_of_nonneg (Mask.nn ..)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Mask.one ..)).trans
        (P.P.one_push s a ht (Real.rpow_nonneg P.nn.le _) (le_of_not_gt (l _ a)))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.le) (Prefix.charge_nn _ _)

lemma lone_hard (b : P.Stopped) (ht : t ∈ P.P.J) (l : Hard P i i₀)
    (u : ∀ k, Hard P i k → k = i₀) (v : ∀ k, Hard P i₀ k → k = i)
    (hf : P.F ≤ threshold P.N) :
    ‖Restore.dev P i t - P.P.push i i₀ t‖ ≤
      Prefix.loss A.n A.b P.M P.q.K (threshold P.N) := by
  rw [← Restore.prim _ _ _ ht]
  apply P.P.other_primitive (P.mask b) (hard_ne l) ht hf
  intro e h
  by_contra! w
  have h₁ : Hard P e.l e.r := by rw [Hard,Trial.w,Mask.value _ e.ne,Edge.mk_eq]; exact w
  have h₂ := (hard_swap ..).mp h₁
  obtain ⟨ne,k,g,f⟩ := Edge.adj_iff.mp h
  rcases (Edge.endpoints _).mp g with rfl|rfl
  · refine ne (Edge.ext f ?_ (hard_ne l)).symm
    rcases f with m|m
    · rw [m] at u; exact .inr (u _ h₁).symm
    · rw [m] at u; exact .inl (u _ h₂).symm
  refine ne (Edge.ext ?_ f (hard_ne l)).symm
  rcases f with m|m
  · rw [m] at v; exact .inr (v _ h₁).symm
  · rw [m] at v; exact .inl (v _ h₂).symm

end
end NewtonI.Coarse

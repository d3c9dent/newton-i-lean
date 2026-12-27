import NewtonI.Coordinates.Grid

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
variable {n : ℕ} {x y : State n} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open Linear Linear.System
open scoped Interval
set_option synthInstance.maxSize 8192

lemma step_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (ha : 0 ≤ a) (F : Orbit.Path a (Op E))
    (s : ℝ) (x : E) (t : ℝ) (ht : t ∈ Icc 0 a) :
    HasDerivWithinAt (fun u => step ha F u s x)
      (F ⟨t,ht⟩ (step ha F t s x)) (Icc 0 a) t := by
  let z := back ha F s x
  let g := fun u => curve ha F u (evolution ha F u z)
  have c : Continuous g := (cont_curve ha F).clm_apply ((evo_cont ha F).clm_apply continuous_const)
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have e : g t = F ⟨t,ht⟩ (step ha F t s x) := by
    unfold g
    rw [at_curve ha _ ht]
    rfl
  rw [← e]
  exact (d.const_add z).hasDerivWithinAt.congr (fun u hu => evolves ha F z hu) (evolves ha F z ht)

theorem projected_system {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [CompleteSpace G]
    (ha : 0 ≤ a) (F : Orbit.Path a (Op E)) (D : E →L[ℝ] G × G)
    (S : Linear.System 0 a G)
    (h : ∀ t : Seg a, ∀ x, D (F t x) = ((D x).2,S.L t (D x).1))
    {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) (x : E) :
    D (step ha F t s x) = S.transfer t s (D x) := by
  have b := uIcc_subset_Icc hs ht
  have e : D (step ha F s s x) = D x := by simp [CoulombR3.Section3.Coordinates.step]
  conv => rhs; rw [← e]
  refine S.frame.unique (x:=fun u => D (step ha F u s x)) hs ht ?_
  intro u hu
  have z := D.hasFDerivAt.comp_hasDerivWithinAt u (step_derivative ha F s x u (b hu))
  rw [h] at z
  exact z.mono b

namespace Twin
open Exterior
variable (T : Twin P Q) {H : Full A.n}
def couple (i j : Fin A.n) : State A.n →L[ℝ] Phase × Phase :=
  ((injX.comp (pos i))+(injY.comp (pos j))).prod
    ((injX.comp (vel i))+(injY.comp (vel j)))

lemma couple_eq (i j : Fin A.n) (z : State A.n) :
    couple i j z = (Dress.join (z i).1 (z j).1,Dress.join (z i).2 (z j).2) := rfl

lemma couple_small (i j : Fin A.n) (z : State A.n) :
    ‖couple i j z‖ ≤ 2 * max ‖z i‖ ‖z j‖ := by
  rw [couple_eq,Prod.norm_def,two_mul]
  simp only [Dress.join,Prod.norm_def]
  apply max_le <;> apply (norm_add_le _ _).trans <;> rw [injX_norm,injY_norm] <;>
    apply add_le_add <;> grind

lemma couple_large (i j : Fin A.n) (z : State A.n) :
    max ‖z i‖ ‖z j‖ ≤ ‖couple i j z‖ := by
  rw [couple_eq]
  have a (x y : R3) : ‖x‖ ≤ ‖Dress.join x y‖ :=
    (congrArg norm (Dress.left_join x y)).ge.trans (outX_norm _)
  have b (x y : R3) : ‖y‖ ≤ ‖Dress.join x y‖ :=
    (congrArg norm (Dress.right_join x y)).ge.trans (outY_norm _)
  simp only [Prod.norm_def]
  exact max_le (max_le_max (a ..) (a ..)) (max_le_max (b ..) (b ..))

lemma arms_sum (i j : H.verts) (t : Seg (P.commonTime Q)) (x : State A.n) :
    ∑ y ∈ Trial.exteriorArms H i j, P.signed Q (Trial.armEdge y) t ((x i).1) =
      T.wall H.verts i t x := by
  rw [T.wall_val]
  refine Finset.sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro k hk
    have p := (Finset.mem_filter.mp hk).2
    have u : k ≠ i.val := fun e => p (e ▸ i.property)
    have v : k ≠ j.val := fun e => p (e ▸ j.property)
    exact ⟨⟨k,by simp [Particles.others,u,v]⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,rfl⟩
  · intro y _
    rw [T.block_val (Trial.outside_ne y),P.signed_pair Q (Trial.outside_ne y)]
    rfl

abbrev duoSys (P Q : Trial A) (H : Full A.n) (e : Edge A.n) :=
  P.pairSystem Q e (Trial.exteriorArms H e.l e.r) (Trial.exteriorArms H e.r e.l)

lemma coupled_law {M : SimpleGraph H.verts} (mt : Matching M) (e : Edge A.n)
    {i j : H.verts} (hi : i.val = e.l) (hj : j.val = e.r) (m : M.Adj i j)
    (t : Seg (P.commonTime Q)) (x : State A.n) :
    couple i j (T.ref M t x) =
      ((couple i j x).2,(duoSys P Q H e).L t (couple i j x).1) := by
  have ne : i.val ≠ j.val := by rw [hi,hj]; exact e.ne
  have a : T.block i j t = P.signed Q e t := by
    rw [T.block_val ne,P.signed_pair Q ne,← Edge.ext (e:=e) (Or.inl hi) (Or.inr hj) ne]
  have z := P.pair_equation Q e (Trial.exteriorArms H e.l e.r) (Trial.exteriorArms H e.r e.l)
    t (Dress.join (x i).1 (x j).1)
  change (Linear.System.outX ((duoSys P Q H e).L t (Dress.join (x i).1 (x j).1)) = _) ∧
    (Linear.System.outY ((duoSys P Q H e).L t (Dress.join (x i).1 (x j).1)) = _) at z
  rw [← hi,← hj,Dress.left_join,Dress.right_join,T.arms_sum,T.arms_sum] at z
  rw [couple_eq,couple_eq,T.paired mt m,T.paired mt m.symm,T.block_symm j i,a]
  refine Prod.ext rfl (Dress.pair_ext ?_ ?_)
  · rw [Dress.left_join,z.1,add_comm]; rfl
  · rw [Dress.right_join,z.2,add_comm]; rfl

lemma binary_step {M : SimpleGraph H.verts} (mt : Matching M) (e : Edge A.n)
    {i j : H.verts} (hi : i.val = e.l) (hj : j.val = e.r) (m : M.Adj i j)
    {s t D : ℝ} (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q)
    (bd : ‖(duoSys P Q H e).transfer t s‖ ≤ D) (x : State A.n) :
    max ‖CoulombR3.Section3.Coordinates.step T.ha (T.ref M) t s x i‖ ‖CoulombR3.Section3.Coordinates.step T.ha (T.ref M) t s x j‖ ≤
      2 * D * max ‖x i‖ ‖x j‖ := by
  have law := projected_system T.ha (T.ref M) (couple i.val j.val) (duoSys P Q H e)
    (T.coupled_law mt e hi hj m) hs ht x
  have lb := couple_large i.val j.val (CoulombR3.Section3.Coordinates.step T.ha (T.ref M) t s x)
  have mid := ((duoSys P Q H e).transfer t s).le_of_opNorm_le bd (couple i.val j.val x)
  have hn : 0 ≤ D := (norm_nonneg _).trans bd
  have ub := mul_le_mul_of_nonneg_left (couple_small i.val j.val x) hn
  rw [law] at lb
  rw [mul_comm 2 D,mul_assoc]
  exact lb.trans (mid.trans ub)

end Twin
end
end NewtonI.Coordinates



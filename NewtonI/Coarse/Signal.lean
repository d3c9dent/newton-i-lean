import NewtonI.Coarse.Disturbance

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

variable {f f' : ℝ → R3} {Y : RoughLeg B.interval D.value f} {Y' : RoughLeg B.interval D.value f'}
  {U : Predict.System} {N R Z W : ℝ} {u₁ : ℝ} {data : RoughFieldData B.Tbar B.T}
def Accurate (P : Trial A) (i j : Fin A.n) (f : ℝ → R3) :=
  (∫ r in P.P.J, ‖P.P.force i j r - f r‖) ≤ slip P.N

lemma Accurate.reverse (h : Accurate P i i₀ f) : Accurate P i₀ i (-f) := by
  unfold Accurate at *
  simp_rw [Physical.Prefix.force,pairForce_antisymmetric (P.P.z _) i i₀,
    Pi.neg_apply,neg_sub_neg,norm_sub_rev (f _)]
  exact h

lemma Accurate.push (h : Accurate P i i₀ f) (g : Integrable f) (ht : t ∈ P.P.J) :
    ‖P.P.push i i₀ t - ∫ u in (0:ℝ)..t, f u‖ ≤ slip P.N := by
  have b : IntegrableOn (P.P.force i i₀) P.P.J := (P.P.cforce i i₀).integrableOn_Icc
  rw [Prefix.push,←intervalIntegral.integral_sub
    ((P.P.cforce i i₀).mono (uIcc_subset_Icc P.P.zero ht)).intervalIntegrable g.intervalIntegrable]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (le_trans ?_ h)
  exact setIntegral_mono_set (b.sub g.integrableOn).norm
    (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc P.P.zero ht)))

structure Source (P : Trial A) (i : Fin A.n) (Z : ℝ) (f : ℝ → R3) : Prop where
  int : Integrable f
  negative : ∀ {t}, t < 0 → f t = 0
  error : ∀ t ∈ P.P.J, ‖discrepancy P i f t‖ ≤ 2*slip P.N
  mass : (∫ u, ‖f u‖) ≤ Z

lemma zero_source (s : P.Stopped) (p : RowPrice P) (z : 0 ≤ Z)
    (h : ∀ j, i ≠ j → ¬ Hard P i j) : Source P i Z 0 := by
  refine ⟨integrable_zero _ _ _,fun _ => rfl,?_,by simpa⟩
  intro t ht
  simp only [discrepancy,Pi.zero_apply,intervalIntegral.integral_zero,sub_zero]
  refine (bounded_row s ht h).trans ?_
  have e := p.loss
  rw [Prefix.loss,add_mul,one_mul] at e
  change P.M + ((P.q.K:ℝ)*Prefix.charge P.N A.b (threshold P.N) + _) ≤ _ at e
  linarith only [e,slip_pos P,Prefix.charge_nn A (threshold P.N)]

lemma live_source (s : P.Stopped) (p : RowPrice P) (h : Hard P i i₀)
    (u : ∀ k, Hard P i k → k = i₀) (v : ∀ k, Hard P i₀ k → k = i)
    (a : Accurate P i i₀ f) (g : Integrable f) (z : ∀ t < 0, f t = 0)
    (r : (∫ t, ‖f t‖) ≤ Z) : Source P i Z f := by
  refine ⟨g,fun {t} ht => z _ ht,?_,r⟩
  intro t ht
  rw [discrepancy,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.P.push i i₀ t) _).trans (add_le_add
    ((lone_hard s ht h u v p.cap).trans p.loss) (a.push g ht))

structure Field (A : Cover.Family) (B : Kit) (D : RoughSpatialField) : Prop where
  time : B.T = A.T
  pos : ∀ t ∈ A.I, D.value t = A.D.B.E t
  neg : ∀ t < 0, D.value t = 0

lemma Field.incl (h : Field A B D) (P : Trial A) : P.P.J ⊆ B.interval :=
  fun _ ht => ⟨B.zero.1.trans ht.1,(P.P.full ht).2.trans_eq h.time.symm⟩

end
end NewtonI.Coarse

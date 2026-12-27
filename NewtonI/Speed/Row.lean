import NewtonI.Speed.Twin
import NewtonI.Speed.Mix

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
variable {i₀ i₁ : Fin A.n} {r₀ s : ℝ}
def Maximal (P : Trial A) (J : Full A.n) (M : ℝ) :=
  ∀ j ∈ J.edgeSet, P.eventW j ≤ P.N^M

def width (bg : Physical.Background) (N M ρ : ℝ) := N ^ (-(1:ℝ)/2+(M+ρ)/2+4*nu bg)
lemma width_pos (P : Trial A) : 0 < width bg P.N M ρ := Real.rpow_pos_of_pos P.nn _

lemma Maximal.row (g : Halt P bg J) (m : Maximal P J M) (w : seedEta bg ≤ M)
    (u : i₀ ∈ J.verts) (i₁ : Fin A.n) (ne : i₀ ≠ i₁) : P.w i₀ i₁ ≤ P.N^M := by
  have h : P.eventW s(i₀,i₁) ≤ P.N ^ M := by
    by_cases p : s(i₀,i₁) ∈ J.edgeSet
    · exact m _ p
    refine le_trans (le_of_not_gt fun v => g _ (.inl ⟨i₀,u,i₁,ne,p,v,rfl⟩))
      (Real.rpow_le_rpow_of_exponent_le P.one w)
  rw [eventW,Trial.label,edge_pair _ ne] at h
  rwa [Trial.w,Mask.value _ ne]

section
open Physical.Mask Physical.Prefix
variable {t : ℝ}
lemma bounded_row (M : ℝ) (b : P.Stopped) (ht : t ∈ P.P.J)
    (l : ∀ k, i₀ ≠ k → P.w i₀ k ≤ P.N ^ M) :
    ‖Restore.dev P i₀ t‖ ≤ P.M + (P.q.K:ℝ)*Prefix.charge P.N A.b (P.N ^ M) := by
  let σ := Mask.ξ P.G.w P.F i₀
  have s := P.mask b
  have eq : Restore.dev P i₀ t = P.P.smooth i₀ σ t + ∑ k ∈ Mask.kept P.G.w P.F i₀,
      σ k • P.P.push i₀ k t := by
    have e : ∑ k ∈ Mask.kept P.G.w P.F i₀, σ k • P.P.push i₀ k t =
        ∑ k, σ k • P.P.push i₀ k t := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro k _ h
      by_cases u : i₀=k
      · rw [←u,P.P.push_self,smul_zero]
      have q : P.w i₀ k ≤ P.F / 2 := le_of_not_ge fun z => h ((mem_kept _).mpr ⟨u,z⟩)
      rw [show σ k = 0 from Mask.low _ s.threshold q,zero_smul]
    rw [e,P.P.smooth_eq _ _ ht,Restore.dev,P.P.vel_eq _ ht]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add (s.smooth i₀ _ ht) ((norm_sum_le ..).trans ?_))
  have k := Mask.degree _ s.stars s.threshold s.large i₀
  calc
    _ ≤ ∑ _ ∈ Mask.kept P.G.w P.F i₀, Prefix.charge P.N A.b (P.N ^ M) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have a := ((mem_kept _).mp hj).1
      rw [norm_smul,Real.norm_of_nonneg (Mask.nn ..)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Mask.one ..)).trans
        (P.P.one_push s a ht (Real.rpow_nonneg P.nn.le _) (l _ a))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.le) (Prefix.charge_nn _ _)
end

variable (w : 3/10 ≤ M) (pos : 0 ≤ ρ)
include w pos
lemma primitive_width (P : Trial A) (bg : Background) :
    Restore.primitive P.N (Restore.bPlus bg) ≤ width bg P.N M ρ ∧
    ∀ {U}, U ≤ 2*lam bg → Restore.coarse P.N U ≤ width bg P.N M ρ := by
  have r := lam_small bg
  norm_num at r
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le P.one
      (by linarith only [Restore.bPlus_small bg,w,pos,nu_pos bg,r])
  intro U h
  exact Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [w,pos,nu_pos bg,h,r])

omit w pos in
lemma impulse (P : Trial A) (M : ℝ) (l : A.b^100 ≤ allowance bg A.n)
    (lg : Real.log P.N ≤ allowance bg A.n) :
    Prefix.charge P.N A.b (P.N^M) ≤ (allowance bg A.n)^2 * P.N^(-(1:ℝ)/2+M/2) := by
  have h : 1 ≤ allowance bg A.n := Real.one_le_rpow P.one (nu_pos bg).le
  have r : Real.sqrt (Real.log P.N) ≤ allowance bg A.n :=
    (Real.sqrt_le_sqrt lg).trans (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h,
      le_self_pow₀ h (by decide)⟩)
  unfold Prefix.charge
  rw [mul_div_assoc,Real.sqrt_mul (Real.log_nonneg P.one),←mul_assoc,sq]
  have e : Real.sqrt (P.N^M / P.N) = P.N^(-(1:ℝ)/2+M/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_sub_one P.nn.ne',←Real.rpow_mul P.nn.le]
    congr 1;ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul l r (Real.sqrt_nonneg _) (zero_le_one.trans h))
    (Real.rpow_nonneg P.nn.le _)

lemma row_cost (P : Trial A) (h : Restore.Room P bg 0 C c) :
    P.M + (P.q.K:ℝ)*Prefix.charge P.N A.b (P.N^M) ≤ 2*width bg P.N M ρ := by
  have b := pin_le P bg 0
  have d : (P.q.K:ℝ) ≤ allowance bg A.n :=
    (by linarith only [b,h.k,Nat.cast_nonneg (α:=ℝ) P.q.K])
  rw [two_mul]
  refine add_le_add (h.reserve.trans (primitive_width w pos P bg).1) ?_
  refine (mul_le_mul d (impulse P M (h.price.trans b) (h.log.trans b))
    (Prefix.charge_nn _ _) ((by positivity : (0:ℝ) ≤ (P.q.K:ℝ)).trans d)).trans ?_
  change P.N^nu bg * ((P.N^nu bg)^2 * _) ≤ _
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn,←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by norm_num;linarith only [pos,nu_pos bg])

end
end NewtonI.Speed


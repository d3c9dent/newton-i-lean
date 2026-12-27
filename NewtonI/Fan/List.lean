import NewtonI.Fan.Record

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix Occupation Net
open scoped Classical
set_option maxRecDepth 3800
variable {A : Cover.Family} {B : NewtonExtended} {q : Settings} {n : ℕ} {t u p d U C D G L r b s : ℝ}

variable {M E : ℝ}
lemma bsmall : beta0 ≤ 1/10 := by unfold beta0;linarith [gsmall]

def exponent (C : ℝ) := 2*Point.cost beta0 C
def C₄ (C : ℝ) := ⌈22 + exponent C⌉₊

lemma per_time (hB : A.D.B = B.toNewtonBackground)
    (h : Uniform (bulkK0 beta0) L M E C) (a : Point.Ready A beta0)
    (hL : A.D.B.L0 = L) (hM : A.M = M) (hE : A.D.B.Emax = E)
    (u : ℝ) (flag : Bool) :
    ∃ S : Finset (Entry B A.n), (S.card:ℝ) ≤ (A.n:ℝ)^exponent C ∧
    ∀ x : Joint A, Available u flag x → x.R.P.s-u ≤ Probe.gap A.n →
      ∃ e ∈ S, FitsEntry C x e := by
  by_cases hu : u ∈ A.I
  · obtain ⟨F,hF,hf,hh⟩ := Joint.lemma_poly_coarse h a hL hM hE hu bpos bsmall
      (Available u flag) (fun _ hx => hx.1)
    let f : F → Entry B A.n := fun y => record hB y.1 (hf y.1 y.2)
    refine ⟨F.attach.image f, (Nat.cast_le.mpr (Finset.card_image_le.trans Finset.card_attach.le)).trans
      hF,?_⟩
    intro x hx hr
    obtain ⟨y,hy,hy'⟩ := hh x hx
    exact ⟨_,Finset.mem_image.mpr ⟨⟨y,hy⟩,Finset.mem_attach _ _,rfl⟩,fits hB hx (hf _ hy) hr hy'⟩
  · exact ⟨∅,by simp [Real.rpow_nonneg],fun x hx => False.elim (hu (x.R.P.full hx.1.2.2.2.2))⟩

abbrev Slot (n : ℕ) := Fin (Probe.slots n) × Bool

lemma slot_card (hn : 3 ≤ (n:ℝ)) :
    (Fintype.card (Slot n):ℝ) ≤ (n:ℝ)^(22:ℝ) := by
  have hp : 1 ≤ (n:ℝ) := by linarith
  simp only [Slot,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Probe.slots]
  push_cast
  rw [show (22:ℝ) = ((20+2:ℕ):ℝ) by norm_num,Real.rpow_natCast,pow_add]
  have he : 4 ≤ (n:ℝ)^2 := by nlinarith
  linarith only [one_le_pow₀ (n:=20) hp,
    mul_le_mul_of_nonneg_left he (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 20)]

theorem directory (hB : A.D.B = B.toNewtonBackground)
    (h : Uniform (bulkK0 beta0) L M E C) (a : Point.Ready A beta0)
    (hL : A.D.B.L0 = L) (hM : A.M = M) (hE : A.D.B.Emax = E) :
    ∃ S : Finset (Entry B A.n), (S.card:ℝ) ≤ (A.n:ℝ)^(C₄ C:ℝ) ∧
      ∀ x : Joint A, x.R.Stopped → x.R.traceSize → x.R.trees beta0 → x.R.L.lamStar ≤ beta0 →
      x.R.room → ∃ e ∈ S, FitsEntry C x e := by
  choose F hF hhit using fun k : Slot A.n =>
    per_time hB h a hL hM hE (Probe.grid A.n k.1) k.2
  refine ⟨Finset.univ.biUnion F,?_,?_⟩
  · apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (Finset.sum_le_sum fun k _ => hF k).trans
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    apply (mul_le_mul_of_nonneg_right (slot_card a.sample) (Real.rpow_nonneg a.pos.le _)).trans
    rw [← Real.rpow_add a.pos]
    exact Real.rpow_le_rpow_of_exponent_le a.one (Nat.le_ceil _)
  · intro x s ha ht hl hr
    obtain ⟨j,hj,hj'⟩ := Probe.endpoint x.R.P.size x.R.P.origin
      (x.R.P.duration.trans A.D.B.hT_le_one)
    let k : Slot A.n := (j,decide (x.i ≠ x.j))
    have hx : Available (Probe.grid A.n k.1) k.2 x :=
      ⟨⟨s,ha,ht,hl,Probe.grid_nonneg _ _,hj⟩,hr,by simp [k]⟩
    obtain ⟨e,he,he'⟩ := hhit k x hx hj'
    exact ⟨e,Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,he⟩,he'⟩

end
end NewtonI.Fan

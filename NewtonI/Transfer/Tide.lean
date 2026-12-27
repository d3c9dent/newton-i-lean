import NewtonI.Transfer.Profile

/-! The relative variational coefficient associated with the constructed
attractive background. The centre is held fixed in the y derivative. -/
open MeasureTheory Set Function Filter
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
open Linear Binary Pair
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192

def spatial (B : NewtonBackground) (t : ℝ) (p : R3) := fderiv ℝ (B.E t) p

structure Gradient (B : NewtonBackground) (H : ℝ) : Prop where
  nn : 0 ≤ H
  de : ∀ t ∈ Icc 0 B.T, ∀ p, HasFDerivAt (B.E t) (spatial B t p) p
  ce : ContinuousOn (uncurry (spatial B)) (Icc 0 B.T ×ˢ univ)
  bd : ∀ t ∈ Icc 0 B.T, ∀ p, ‖spatial B t p‖ ≤ H
  sym : ∀ t ∈ Icc 0 B.T, ∀ p u v, ⟪spatial B t p u,v⟫ = ⟪u,spatial B t p v⟫

theorem VP.Picard.Initial.gradient (I : Initial) {T : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀) :
    Gradient (I.ref ht hT) I.H := by
  let S := (I.positiveData ht hT).solution
  have he (t) (h : t ∈ Icc 0 T) : (I.ref ht hT).E t = S.E t := funext (S.e_eq h)
  have hj (t) (h : t ∈ Icc 0 T) (p) : spatial (I.ref ht hT) t p = S.J t p := by
    rw [spatial,he t h,(S.de t h p).fderiv]
  have hd (t) (h : t ∈ Icc 0 T) (p) :
      HasFDerivAt ((I.ref ht hT).E t) (spatial (I.ref ht hT) t p) p := by
    rw [hj t h,he t h]
    exact S.de t h p
  refine ⟨I.H_pos.le,hd,S.cj.congr (fun z hz => hj z.1 hz.1 z.2),?_,?_⟩
  · intro t h p
    exact (hd t h p).le_of_lip' I.H_pos.le
      (Eventually.of_forall fun q => I.reference_gradient ht hT _ h q p)
  · intro t h p u v
    rw [hj t h]
    exact S.sym t h p u v

namespace Binary
variable {H S t : ℝ} {B : NewtonBackground}

def tideY (B : NewtonBackground) (S t : ℝ) (y c : R3) : Endo R3 :=
  (1/2:ℝ) • (spatial B t (c + (S/2) • y) + spatial B t (c - (S/2) • y))

lemma tideY_deriv (g : Gradient B H) (hs : 0 < S) (ht : t ∈ Icc 0 B.T) (y c : R3) :
    HasFDerivAt (fun z => tide B S t z c) (tideY B S t y c) y := by
  have hi := (hasFDerivAt_id (𝕜:=ℝ) y).const_smul (S/2)
  have hp := (g.de t ht (c + (S/2) • y)).comp y (hi.const_add c)
  have hm := (g.de t ht (c - (S/2) • y)).comp y (hi.const_sub c)
  refine ((hp.sub hm).const_smul S⁻¹).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro d
  change S⁻¹ • (spatial B t (c + (S/2) • y) ((S/2) • d) -
      spatial B t (c - (S/2) • y) (-((S/2) • d))) =
    (1/2:ℝ) • (spatial B t (c + (S/2) • y) d + spatial B t (c - (S/2) • y) d)
  rw [map_neg,map_smul,map_smul,sub_neg_eq_add,← smul_add,smul_smul,
    show S⁻¹*(S/2) = 1/2 from by field_simp]

lemma tideY_bound (g : Gradient B H) (ht : t ∈ Icc 0 B.T) (S : ℝ) (y c : R3) :
    ‖tideY B S t y c‖ ≤ H := by
  rw [tideY,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  linarith [g.bd t ht (c+(S/2) • y),g.bd t ht (c-(S/2) • y)]

namespace Setup
variable (D : Setup) {n : ℕ} {b M : ℝ} {x : Two}

def Jrel (x : Two) (t : ℝ) := tideY D.B D.S t (D.y x t) (D.c x t)
def Lrel (x : Two) (t : ℝ) : Endo R3 :=
  (-2:ℝ) • DK (D.y x t) + D.Jrel x t

theorem cJrel (g : Gradient D.B H) (x : Two) :
    ContinuousOn (D.Jrel x) (Icc 0 D.B.T) := by
  have h (i : Fin 2) : ContinuousOn (fun t => spatial D.B t (D.trace x t i).1) (Icc 0 D.B.T) :=
    g.ce.comp (continuousOn_id.prodMk
      ((continuous_apply i).comp_continuousOn (D.cont x)).fst) (fun _ ht => ⟨ht,trivial⟩)
  apply ((h 0).add (h 1) |>.const_smul (1/2:ℝ)).congr
  intro t _
  rw [Jrel,tideY,y,c,D.plus,D.minus]
  rfl

theorem cLrel (g : Gradient D.B H) (h : Survives D n b M x) :
    ContinuousOn (D.Lrel x) (Icc 0 D.B.T) := by
  have hk : ContinuousOn (fun t => DK (D.y x t)) (Icc 0 D.B.T) :=
    fun _ ht => (DK_cont (h.orbit.pos _ ht)).comp_continuousWithinAt (D.cy x _ ht)
  exact (hk.const_smul (-2:ℝ)).add (D.cJrel g x)

def relativeSystem (g : Gradient D.B H) (h : Survives D n b M x) :
    Linear.System 0 D.B.T R3 := ⟨D.B.hT.le,D.Lrel x,D.cLrel g h⟩

theorem Lrel_bound (g : Gradient D.B H) (h : Survives D n b M x) (ht : t ∈ Icc 0 D.B.T) :
    ‖D.Lrel x t‖ ≤ H + 4/‖D.y x t‖^3 := by
  unfold Lrel
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hj : ‖D.Jrel x t‖ ≤ H := tideY_bound g ht _ _ _
  have hk := DK_op (h.orbit.pos t ht)
  rw [show 4/‖D.y x t‖^3 = 2*(2/‖D.y x t‖^3) by ring]
  linarith

end Setup
end Binary
end
end NewtonI

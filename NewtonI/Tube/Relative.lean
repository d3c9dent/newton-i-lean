import NewtonI.Tube.Reference

/-! Physical relative error for two histories in a common tube,
including the S factor on their centre displacement. -/
open Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Tube.Model
open Binary Linear Pair Transfer
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 8192
variable (A : Model) {s t e f d : ℝ} {U V : History}

lemma absorb_const : (A.B+10)*A.b ≤ A.b^(⌈A.B⌉₊+110) := by
  have h₁ := pow_covers A.large A.B
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) A.large 4
  have h₃ := mul_le_mul h₁ h₂ (by norm_num) (by have := A.bp; positivity)
  have h₄ : A.B+10 ≤ A.b^(⌈A.B⌉₊+4) := by
    rw [pow_add]; linarith [A.B4]
  apply (mul_le_mul_of_nonneg_right h₄ A.bp.le).trans
  rw [← pow_succ]
  exact pow_le_pow_right₀ A.b1 (by omega)

lemma absorb {a D F w : ℝ} (hw : 0 ≤ w) (ha : a ≤ 2*A.b*w)
    (hd : D ≤ 4*w) (hf : F ≤ A.B*A.b*w) :
    A.b^A.p*(a+D+F)+D ≤ A.b^A.p₁*w := by
  have hp := A.bp
  have h₁ := one_le_pow₀ (n:=A.p) A.b1
  have h₂ := le_mul_of_one_le_left hw A.b1
  have h₃ := mul_le_mul_of_nonneg_right A.absorb_const hw
  have h₄ : a+D+F+4*w ≤ A.b^(⌈A.B⌉₊+110)*w := by linarith only [ha,hd,hf,h₂,h₃]
  rw [A.p₁_eq,Nat.add_assoc,pow_add]
  linarith only [hd,mul_le_mul_of_nonneg_left h₄ (pow_nonneg hp.le A.p),
    le_mul_of_one_le_left hw h₁]

lemma drive_le : 2+2*A.H ≤ A.B := by
  change _ ≤ 4+4*A.H+A.R*A.U
  linarith [A.hn,mul_nonneg A.rn A.up.le]
lemma coeff_le : A.R*A.U ≤ A.B := by
  change _ ≤ 4+4*A.H+A.R*A.U
  linarith [A.hn]

lemma er_bound (h : Solves A.D U s t e) (h' : Solves A.D V s t f) {u : ℝ}
    (hu : u ∈ uIcc s t) : ‖U.er u-V.er u‖ ≤ 2*(e/A.S)+2*(f/A.S) :=
  (norm_sub_le _ _).trans (add_le_add (h.be _ hu) (h'.be _ hu))

lemma dv_sub (h : Solves A.D U s t e) (h' : Solves A.D V s t f) {u : ℝ}
    (hu : u ∈ uIcc s t) :
    HasDerivWithinAt (fun v => (U.v v-V.v v)-(U.er v-V.er v))
      (U.R A.D u-V.R A.D u) (uIcc s t) u := by
  exact ((h.dv _ hu).sub (h'.dv _ hu)).congr (fun _ _ => by rw [Pi.sub_apply]; abel) (by rw [Pi.sub_apply]; abel)

lemma da_sub (h : Solves A.D U s t e) (h' : Solves A.D V s t f) {u : ℝ}
    (hu : u ∈ uIcc s t) :
    HasDerivWithinAt (fun v => (U.a v-V.a v)-(U.ec v-V.ec v))
      (U.J A.D u-V.J A.D u) (uIcc s t) u := by
  exact ((h.da _ hu).sub (h'.da _ hu)).congr (fun _ _ => by rw [Pi.sub_apply]; abel) (by rw [Pi.sub_apply]; abel)

lemma rel_driven (h : Solves A.D U s t e) (h' : Solves A.D V s t f)
    (hu : A.close U s t) (hv : A.close V s t)
    (hd : ∀ u ∈ uIcc s t, ‖U.c u-V.c u‖ ≤ d) :
    Driven A.system s t (fun u => U.y u-V.y u) (fun u => U.v u-V.v u)
      (fun u => U.er u-V.er u) (A.defect U V) A.B (A.R*A.U*A.b*d)
      (2*(e/A.S)+2*(f/A.S)) := by
  refine ⟨fun _ hw => (h.dy _ hw).sub (h'.dy _ hw),?_,h.cr.sub h'.cr,A.cdefect h h' hu hv,
    by rw [h.er,h'.er,sub_zero],fun _ => A.er_bound h h',?_⟩
  · intro u hw
    rw [defect,add_sub_cancel]
    exact A.dv_sub h h' hw
  · intro u hw
    apply (A.defect_bound (h.within hw) (hu u hw) (hv u hw)).trans
    exact add_le_add (mul_le_mul_of_nonneg_right A.drive_le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hd _ hw) (mul_nonneg (mul_nonneg A.rn A.up.le) A.bp.le))

theorem relative (h : Solves A.D U s t e) (h' : Solves A.D V s t f)
    (hu : A.close U s t) (hv : A.close V s t)
    (hd : ∀ u ∈ uIcc s t, ‖U.c u-V.c u‖ ≤ d) :
    A.S * U.relGap V t ≤ A.b^A.p₁ * (A.S * U.relGap V s + max e f + A.S*d) := by
  have h₀ := (norm_nonneg _).trans (hd _ left_mem_uIcc)
  have hp := A.bp
  have hs := A.sp
  have hr := A.rn
  have ha := A.up
  have h₁ : 0 ≤ A.R*A.U*A.b*d := by positivity
  have h₂ := (A.rel_driven h h' hu hv hd).bound A.robust.relative A.large A.unit
    h.start h.finish A.Bp h₁
  let w := U.relGap V s + max e f/A.S + d
  have hm := h.nn.trans (le_max_left e f)
  have hl := U.rel_nn V s
  have he := div_nonneg hm hs.le
  have hw : 0 ≤ w := by unfold w; positivity
  have h₃ : U.relGap V s ≤ 2*A.b*w := by
    apply le_trans _ (le_mul_of_one_le_left hw (show 1 ≤ 2*A.b by linarith [A.b1]))
    unfold w; linarith
  have h₄ : 2*(e/A.S)+2*(f/A.S) ≤ 4*w := by
    unfold w
    linarith only [div_le_div_of_nonneg_right (le_max_left e f) hs.le,
      div_le_div_of_nonneg_right (le_max_right e f) hs.le,hl,h₀]
  have h₅ : A.R*A.U*A.b*d ≤ A.B*A.b*w :=
    mul_le_mul (mul_le_mul_of_nonneg_right A.coeff_le hp.le)
      (by unfold w; linarith) h₀ (mul_nonneg A.Bp.le hp.le)
  have h₆ : U.relGap V t ≤ A.b^A.p₁*w := h₂.trans (A.absorb hw h₃ h₄ h₅)
  apply (mul_le_mul_of_nonneg_left h₆ hs.le).trans_eq
  unfold w
  rw [mul_left_comm,mul_add A.S,mul_add A.S,mul_div_cancel₀ _ hs.ne']

end
end NewtonI.Tube.Model

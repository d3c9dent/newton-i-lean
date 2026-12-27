import NewtonI.Tube.Pack

/-! Coupled position and centre differences. The force bound is
uniform in b after the centre has been scaled by b. -/
open Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Tube
open Binary Linear Pair Transfer
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 8192
namespace History
variable (U V : History)
def X (u : ℝ) := (U.y u-V.y u,U.c u-V.c u)
def W (u : ℝ) := (U.v u-V.v u,U.a u-V.a u)
def E (u : ℝ) := (U.er u-V.er u,U.ec u-V.ec u)
def scaled (b u : ℝ) := ‖(pack b (U.X V u),pack b (U.W V u))‖
lemma scaled_lower {b : ℝ} (hb : 1 ≤ b) (u : ℝ) : U.gap V u ≤ U.scaled V b u := by
  have hp := zero_lt_one.trans_le hb
  rw [gap_eq,rel_eq,cen_eq,scaled,Prod.norm_def]
  refine max_le (max_le (le_max_of_le_left (pack_first _ (U.X V u)))
    (le_max_of_le_right (pack_first _ (U.W V u)))) (max_le ?_ ?_)
  · exact le_max_of_le_left ((le_mul_of_one_le_left (norm_nonneg _) hb).trans
      (pack_second hp (U.X V u)))
  · exact le_max_of_le_right ((le_mul_of_one_le_left (norm_nonneg _) hb).trans
      (pack_second hp (U.W V u)))
lemma scaled_upper {b : ℝ} (hb : 1 ≤ b) (u : ℝ) : U.scaled V b u ≤ 2*b*U.gap V u := by
  have hp := zero_lt_one.trans_le hb
  have hh := le_mul_of_one_le_left (U.gap_nn V u) hb
  rw [scaled,Prod.norm_def]
  refine max_le ((pack_upper hp _).trans ?_) ((pack_upper hp _).trans ?_)
  · change ‖U.y u-V.y u‖+b*‖U.c u-V.c u‖ ≤ _
    linarith only [U.y_le V u,mul_le_mul_of_nonneg_left (U.c_le V u) hp.le,hh]
  · change ‖U.v u-V.v u‖+b*‖U.a u-V.a u‖ ≤ _
    linarith only [U.v_le V u,mul_le_mul_of_nonneg_left (U.a_le V u) hp.le,hh]
end History
namespace Model
variable (A : Model) {s t u e f : ℝ} {U V : History}
def G (U V : History) (u : ℝ) := (A.defect U V u,U.J A.D u-V.J A.D u)

lemma rescale_error {e : ℝ} (he : 0 ≤ e) : A.b*e ≤ e/A.S := by
  rw [le_div_iff₀ A.sp]
  linarith only [mul_le_mul_of_nonneg_right A.small he]

lemma E_bound (h : Solves A.D U s t e) (h' : Solves A.D V s t f) (hu : u ∈ uIcc s t) :
    ‖pack A.b (U.E V u)‖ ≤ 3*((e+f)/A.S) := by
  apply (pack_upper A.bp _).trans
  change ‖U.er u-V.er u‖+A.b*‖U.ec u-V.ec u‖ ≤ _
  have h₁ := (norm_sub_le _ _).trans (add_le_add (h.bc u hu) (h'.bc u hu))
  rw [add_div]
  linarith only [A.er_bound h h' hu,mul_le_mul_of_nonneg_left h₁ A.bp.le,
    A.rescale_error h.nn,A.rescale_error h'.nn]

lemma J_bound (ht : u ∈ A.I) (U V : History) :
    A.b*‖U.J A.D u-V.J A.D u‖ ≤ 2*A.H*‖pack A.b (U.X V u)‖ := by
  have hj := mean_lip A.field A.sp ht (U.y u) (V.y u) (U.c u) (V.c u)
  have hx : ‖U.y u-V.y u‖ ≤ ‖pack A.b (U.X V u)‖ := pack_first A.b (U.X V u)
  have hc : A.b*‖U.c u-V.c u‖ ≤ ‖pack A.b (U.X V u)‖ := pack_second A.bp (U.X V u)
  have hs := mul_le_mul_of_nonneg_right A.small (norm_nonneg (U.y u-V.y u))
  unfold History.J
  linarith only [mul_le_mul_of_nonneg_left hj A.bp.le,mul_le_mul_of_nonneg_left hx A.hn,
    mul_le_mul_of_nonneg_left hc A.hn,mul_le_mul_of_nonneg_left hs A.hn,
    mul_nonneg A.hn (norm_nonneg (U.y u-V.y u))]

lemma G_bound (ht : u ∈ A.I)
    (hu : ‖U.y u-A.y₀ u‖ ≤ radius A.b) (hv : ‖V.y u-A.y₀ u‖ ≤ radius A.b) :
    ‖pack A.b (A.G U V u)‖ ≤ A.B*‖pack A.b (U.X V u)‖ := by
  apply (pack_upper A.bp _).trans
  have hx : ‖U.y u-V.y u‖ ≤ ‖pack A.b (U.X V u)‖ := pack_first A.b (U.X V u)
  have hc : A.b*‖U.c u-V.c u‖ ≤ ‖pack A.b (U.X V u)‖ := pack_second A.bp (U.X V u)
  have hn := A.hn
  change ‖A.defect U V u‖+A.b*‖U.J A.D u-V.J A.D u‖ ≤
    (4+4*A.H+A.R*A.U)*‖pack A.b (U.X V u)‖
  linarith only [A.defect_bound ht hu hv,A.J_bound ht U V,
    mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2+2*A.H),
    mul_le_mul_of_nonneg_left hc (mul_nonneg A.rn A.up.le),norm_nonneg (pack A.b (U.X V u))]

lemma joint_driven (h : Solves A.D U s t e) (h' : Solves A.D V s t f)
    (hu : A.close U s t) (hv : A.close V s t) :
    Driven A.system.withCentre s t (pack A.b ∘ U.X V) (pack A.b ∘ U.W V)
      (pack A.b ∘ U.E V) (pack A.b ∘ A.G U V) A.B 0 (3*((e+f)/A.S)) := by
  refine combine (x:=U.X V) (v:=U.W V) (e:=U.E V) (g:=A.G U V) (pack A.b) A.system.withCentre A.system (fun u => pack_L A.system u A.b) ?_ ?_
    ((h.cr.sub h'.cr).prodMk (h.cc.sub h'.cc))
    ((A.cdefect h h' hu hv).prodMk (h.cJ.sub h'.cJ)) ?_
    (fun _ => A.E_bound h h') (fun u hw => A.G_bound (h.within hw) (hu u hw) (hv u hw))
  · intro u hw
    exact ((h.dy _ hw).sub (h'.dy _ hw)).prodMk ((h.dc _ hw).sub (h'.dc _ hw))
  · intro u hw
    refine ((A.dv_sub h h' hw).prodMk (A.da_sub h h' hw)).congr_deriv ?_
    rw [G,Prod.mk_add_mk,zero_add,defect,History.X,add_sub_cancel]
  · simp [History.E,h.er,h'.er,h.ec,h'.ec]

theorem joint (h : Solves A.D U s t e) (h' : Solves A.D V s t f)
    (hu : A.close U s t) (hv : A.close V s t) :
    U.gap V t ≤ A.b^A.p₁ * (U.gap V s + (e+f)/A.S) := by
  have h₁ := (A.joint_driven h h' hu hv).bound A.robust.joint A.large A.unit
    h.start h.finish A.Bp le_rfl
  have hp := A.bp
  have hc := A.Bp
  have h₂ := div_nonneg (add_nonneg h.nn h'.nn) A.sp.le
  have h₃ := U.gap_nn V s
  have h₄ := add_nonneg h₃ h₂
  apply (U.scaled_lower V A.b1 t).trans
  apply h₁.trans
  apply A.absorb h₄
  · exact (U.scaled_upper V A.b1 s).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right h₂) (by positivity))
  · linarith only [h₂,h₃]
  · exact mul_nonneg (mul_pos hc hp).le h₄

end Model
end
end NewtonI.Tube

import NewtonI.Single.Restart

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 Interval
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 90000

variable {N m q M a b c K B d : ℝ}
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}
open Particles Physical Physical.Trial Physical.Prefix
variable {A : Cover.Family} {R S : Trial A} {bg : Background} {e : Edge A.n}
  {s v Z Y : ℝ} {i j : Fin A.n}
open Binary Tube

lemma common_reference (h : R.P.tiny e)
    (p : R.P.Controlled e.l e.r E) (q : S.P.Controlled e.l e.r E)
    (hs : s ∈ R.commonSet S) (ht : t ∈ R.commonSet S)
    (first : x R S e s = 0) (second : w R S e s = 0)
    (near : ∀ u ∈ R.commonSet S, beside R S e u Y)
    (small : Y + A.b^A.p*(E/A.S) + 2*E/A.S ≤ A.δ) :
    ‖x R S e t‖ ≤ A.b^A.p*(2*E+A.S*Y) := by
  have hp := R.P.members p
  have hq := S.P.members q
  have pos := (norm_nonneg _).trans (p _ R.P.zero).1
  have nn := (norm_nonneg _).trans ((near _ hs) _ (Or.inl rfl)).1
  have ep := div_nonneg pos A.D.hs.le
  have h₀ : E/A.S ≤ A.δ := by
    rw [mul_div_assoc] at small
    linarith only [nn,ep,small,mul_nonneg (pow_nonneg A.bp.le A.p) ep]
  have valid := R.P.valid R.init h
  let U := R.P.actual e.l e.r
  let V := S.P.actual e.l e.r
  let W := R.P.ref e.l e.r
  have eq : U.relGap V s = 0 := rel_gap first second
  have close : V.gap U s ≤ Y := by
    rw [V.gap_symm,U.gap_eq,eq]
    exact max_le nn (cen_gap (near s hs))
  have r := reset hp R.P.origin (R.common_left S hs) (R.common_left S ht)
  have k := reset hq S.P.origin (R.common_right S hs) (R.common_right S ht)
  have band : V.gap W s + 2*E/A.S ≤ A.δ :=
    (add_le_add_left ((V.gap_triangle U W s).trans
      (add_le_add close (R.P.tracking valid p h₀ (R.common_left S hs)))) _).trans small
  let M := A.model _ valid
  have hv := M.remains (k.solves A.scale) band
  have hu := M.remains (hp.solves A.scale)
    (show U.gap W 0 + E/A.S ≤ A.δ by rw [show U.gap W 0 = 0 from R.P.actual_zero ..,zero_add];exact h₀)
  have sub : uIcc s t ⊆ R.commonSet S := uIcc_subset_Icc hs ht
  have bound : A.S*U.relGap V t ≤ A.b^A.p*(A.S*U.relGap V s+max (2*E) (2*E)+A.S*Y) :=
    A.pair valid r k (fun u a => (hu u (by rw [uIcc_of_le R.P.origin]; exact R.common_left S (sub a))).trans
      (M.δ_lt 3).le) (fun u a => (hv u a).trans (M.δ_lt 3).le)
      (fun u a => centre_estimate ((near _ (sub a)) _ (Or.inl rfl)).1
        ((near _ (sub a)) _ (Or.inr rfl)).1) t right_mem_uIcc
  rw [eq,mul_zero,zero_add,max_self] at bound
  exact rel_lower.trans bound

end
end NewtonI.Slow

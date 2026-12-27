import CoulombR3.Section3.CountRefresh
import CoulombR3.Section3.CountComparisons
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


lemma stamp_read (a : Tags D m) (e : D.edgeSet) :
    normStamp (tagged D a) e.1 = (a e).val / (m:ℝ) := by
  simp [normStamp,tagged,e.property]

lemma stamp_same (a : Tags D m) (e : D.edgeSet) (j : Fin m)
    (w : Sym2 V) (hw : w ≠ e.val) :
    normStamp (tagged D (update a e j)) w = normStamp (tagged D a) w := by
  have t : ∀ h : w ∈ D.edgeSet, (⟨w,h⟩ : D.edgeSet) ≠ e :=
    fun _ q => hw (congrArg Subtype.val q)
  by_cases he : w ∈ D.edgeSet
  · simp [normStamp,tagged,he,update_of_ne (t he)]
  · simp [normStamp,tagged,he]

lemma unaffected (a : Tags D m) {x u y : V} (e : D.edgeSet) (ee : e.val = s(x,u))
    (j : Fin m) (yx : y ≠ x) (yu : y ≠ u) :
    vertexVariation (tagged D (update a e j)) y = vertexVariation (tagged D a) y := by
  have ev (v : V) := stamp_same a e j s(y,v) (by simp [ee,yx,yu])
  unfold vertexVariation
  simp only [show (tagged D (update a e j)).sub = (tagged D a).sub from rfl,ev]

def tilt (h : ℕ) (a : Tags D m) (v : V) :=
  Real.exp (-(h:ℝ) * vertexVariation (tagged D a) v)

lemma local_tilt (hm : 0 < m) (hh : 1 ≤ h) (hhm : h ≤ 101*m)
    (a : Tags D m) {x u v : V} (uv : u ≠ v) (eq : subNhd (core D) x = {u,v})
    (e : D.edgeSet) (ee : e.val = s(x,u)) :
    ∑ j : Fin m, tilt h (update a e j) x ≤ (m:ℝ) * (103 / h) := by
  have hv : D.Adj x v := (doublePrune_le (graph D)).2
    (show (core D).Adj x v from (Finset.mem_filter.mp
      (show v ∈ subNhd (core D) x by simp [eq])).2)
  let f : D.edgeSet := ⟨s(x,v),hv⟩
  have ne : s(x,v) ≠ e.val := by
    rw [ee,Ne,Sym2.eq_iff]
    rintro (⟨_,rfl⟩|⟨rfl,rfl⟩) <;> exact uv rfl
  have t := treesum_tilt_step hm hh hhm (a f)
  rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hm)] at t
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) t
  intro j _
  rw [tilt,vertexVariation_eq_pair (tagged D (update a e j)) (v:=x) uv eq,stamp_same _ e j _ ne, ←ee,stamp_read,update_self]
  change Real.exp (-(h:ℝ) * |j.val / (m:ℝ) - normStamp (tagged D a) f.val|) = _
  rw [stamp_read,abs_sub_comm,←sub_div,abs_div,abs_of_pos (Nat.cast_pos.mpr hm : (0:ℝ) < m),mul_div_assoc]

end
end CoulombR3.Section3.Counting

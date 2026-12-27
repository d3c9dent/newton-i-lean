import NewtonI.Append.Scale

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Append
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {u v x y : V} {e f : Sym2 V} {n m j R : ℕ}
variable {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ} {M C : ℝ}
variable {D H J : Support V} {F : Finset (Sym2 V)}
local notation "rk" => CoulombR3.Section3.exteriorRank

variable {K L : ℕ} {δ N c B α ε z : ℝ} {high : Prop}

variable (h : Scale K R L δ N c B C α ε) (P : rankBudget K R δ N M c B F w wl)
include h P

theorem appended (hm : 0 < m) (A : Pairs H F M (N^(1-ε)) w)
    (W : Prices M (N^(1-ε)) w wl) (hl : n ≤ L) (S : Finset (Support V))
    (good : ∀ D ∈ S, D.Connected ∧ D.edgeSet.Nonempty ∧
      D.edgeSet.ncard ≤ n+R ∧ rk F D + 2 ≤ R ∧
      Disjoint H.edgeSet D.edgeSet ∧ (H.verts ∩ D.verts).Nonempty ∧
      (high → 1 < rk F D + (H.verts ∩ D.verts).ncard)) :
    ∑ D ∈ S, supportF hm D (capFactor M w D) wl C ≤ bound n N c (ε+drop high α ε) := by
  have hall : ∀ D ∈ S, ∃ J, Grown H D J F (N^(1-ε)) M C high w wl := by
    intro D hd
    obtain ⟨hc,_,_,_,hs,ht,hi⟩ := good D hd
    exact enlarge A W hc hs ht hi
  choose! t ht using hall
  apply le_trans (Finset.sum_le_sum fun D hd =>
    supportF_le_connected hm D (good D hd).1 M C w wl W.nn)
  apply gather h S (fun D => (t D).edgeSet.ncard) (fun D => rk F (t D)) _ _ hl
  · intro D hd
    obtain ⟨_,_,hs,hr,_⟩ := good D hd
    exact ⟨(ht D hd).size.trans (Nat.add_le_add_right hs _),(ht D hd).rank.trans hr⟩
  intro a b _ hb hs U hu
  apply le_trans _ (exp_two h.pos (zero_lt_one.trans h.growth))
  apply divide (H:=H) W h.pos h.large h.growth h.cost h.stamps h.eps h.unit
    (h.rank b) (h.fall b) P U t _ hs hb
  intro D hd
  obtain ⟨hm,hp⟩ := hu D hd
  exact ⟨(good D hm).1,(good D hm).2.1,ht D hm,hp⟩

theorem absolute (hm : 0 < m) (hw : ∀ e l, 0 ≤ wl e l) (hl : n ≤ L)
    (S : Finset (Support V))
    (good : ∀ D ∈ S, D.Connected ∧ D.edgeSet.ncard ≤ n+R ∧ rk F D ≤ R ∧
      rankThreshold K δ (rk F D) ≤ z) :
    ∑ D ∈ S, supportF hm D (capFactor M w D) wl C ≤ bound n N c (ε+(ε+z)) := by
  have hn := zero_lt_one.trans h.growth
  apply gather h S (fun D => D.edgeSet.ncard) (rk F) _ _ hl
  · intro D hd
    obtain ⟨_,hs,hr,_⟩ := good D hd
    exact ⟨by omega,hr⟩
  intro a b _ hb hs U hu
  rcases U.eq_empty_or_nonempty with hU|⟨D,hd⟩
  · rw [hU,Finset.sum_empty,bound]; positivity
  have hz := (good D (hu D hd).1).2.2.2
  rw [(hu D hd).2.2] at hz
  apply le_trans _ (exp_two h.pos hn)
  apply exterior_absolute F h.pos h.large h.growth h.cost w hm wl hw a b U _ hs (weak h)
  · exact (P b hb).trans (Real.rpow_le_rpow_of_exponent_le h.growth.le hz)
  intro J hj
  exact ⟨(good J (hu J hj).1).1,(hu J hj).2⟩

end
end NewtonI.Append

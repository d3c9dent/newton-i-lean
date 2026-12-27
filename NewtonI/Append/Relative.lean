import NewtonI.Append.Sum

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

def selectedRate (K : ℕ) (δ α ε : ℝ) (g j : ℕ) :=
  if rankThreshold K δ (g+j) ≤ -60 then (-20:ℝ) else ε-α*j

def Witness (K R : ℕ) (δ N M c B α ε : ℝ) (H : Support V) (F : Finset (Sym2 V))
    (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ) :=
  let W := weightP (G:=(⊤ : SimpleGraph V)) M c B (Real.log N) w wl
  (∀ i j, i ∈ H.verts → i ≠ j → s(i,j) ∉ H.edgeSet → w s(i,j) ≤ M) ∧
  ∃ J : Marks V m, J.1.sub = H ∧ 0 < W J ∧ graphSizeD c B (Real.log N) J.1 ≤ 100 ∧
    ∀ j ≤ R-stampedRank F J.1, extensionWeight F W ⌊300*c*Real.log N⌋₊ J j ≤
      cutoff29 N α ε (rankThreshold K δ) (stampedRank F J.1) j

def extra (F : Finset (Sym2 V)) (H D : Support V) :=
  rk F D + (H.verts ∩ D.verts).ncard - 1

theorem relative (h : Scale K R L δ N c B C α ε)
    (P : Witness K R δ N M c B α ε H F w wl)
    (hm : 0 < m) (mp : 0 < M) (hw : ∀ e, 0 ≤ w e) (hwl : ∀ e l, 0 ≤ wl e l) (hl : n ≤ L)
    (S : Finset (Support V))
    (good : ∀ D ∈ S, D.Connected ∧ D.edgeSet.Nonempty ∧
      D.edgeSet.ncard ≤ n+R ∧ rk F H + extra F H D ≤ R ∧
      Disjoint H.edgeSet D.edgeSet ∧ (H.verts ∩ D.verts).Nonempty ∧
      selectedRate K δ α ε (rk F H) (extra F H D) ≤ z) :
    ∑ D ∈ S, supportF hm D (capFactor M w D) wl C ≤ bound n N c (ε+(ε+z)) := by
  obtain ⟨low,J,rfl,pos,sz,budget⟩ := P
  obtain ⟨s1,s2⟩ := max_le_iff.mp sz
  have hn := zero_lt_one.trans h.growth
  have sh : (edgeCount J.1:ℝ) ≤ 100*c*Real.log N := by
    rw [mul_assoc]; exact (div_le_iff₀ (mul_pos h.pos (Real.log_pos h.growth))).mp s1
  apply gather h S (fun D => D.edgeSet.ncard) (extra F J.1.sub) _ _ hl
  · intro D hd
    obtain ⟨_,_,hs,hr,_⟩ := good D hd
    exact ⟨by omega,by omega⟩
  intro a b _ hb hs U hu
  rcases U.eq_empty_or_nonempty with hU|⟨D,hd⟩
  · rw [hU,Finset.sum_empty,bound]; positivity
  obtain ⟨_,_,_,hr,_,_,hz⟩ := good D (hu D hd).1
  rw [(hu D hd).2.2] at hr hz
  have lim : edgeCount J.1+a ≤ ⌊300*c*Real.log N⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) a]
  refine support_sum_relwords mp h.pos h.large h.growth R h.join w hw wl hwl hm J F a b _
    pos sh ((div_le_iff₀ h.large).mp s2) hs lim hb U ?_ ?_
  · intro E he
    obtain ⟨hc,ne,_,_,ds,meet,_⟩ := good E (hu E he).1
    refine ⟨hc,ne,(hu E he).2.1,ds,meet,?_,(hu E he).2.2⟩
    intro i j hi ad
    exact low i j hi (E.adj_sub ad).ne (Set.disjoint_left.mp ds.symm ad)
  have le : b ≤ R - stampedRank F J.1 := by
    change stampedRank F J.1 + b ≤ R at hr
    omega
  apply le_trans (budget b le)
  unfold cutoff29
  change selectedRate K δ α ε (stampedRank F J.1) b ≤ z at hz
  unfold selectedRate at hz
  split <;> rename_i test <;> simp only [test,↓reduceIte] at hz <;>
    exact Real.rpow_le_rpow_of_exponent_le h.growth.le hz

end
end NewtonI.Append

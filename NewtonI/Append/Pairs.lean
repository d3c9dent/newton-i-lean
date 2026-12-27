import NewtonI.Append.Edge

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

variable {Z : ℝ}

structure Pairs (H : Support V) (F : Finset (Sym2 V)) (M Z : ℝ) (w : Sym2 V → ℝ) : Prop where
  covers : ∀ i ∈ H.verts, ∃ j, H.Adj i j
  free : ∀ {i j}, H.Adj i j → s(i,j) ∉ F
  high : ∀ {i j}, H.Adj i j → Z ≤ w s(i,j)
  low : ∀ {i j a b}, H.Adj i j → (a = i ∨ a = j) → a ≠ b → s(a,b) ≠ s(i,j) → w s(a,b) ≤ M

structure Prices (M Z : ℝ) (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ) : Prop where
  threshold : 0 < M
  unit : 1 ≤ Z
  nn : ∀ e l, 0 ≤ wl e l
  sum : ∀ e, ∑ l, wl e l = w e

variable (P : Pairs H F M Z w) (L : Prices M Z w wl)
include P L in
lemma one_edge (ha : H.Adj u v) (hu : u ∈ D.verts) (he : s(u,v) ∉ D.edgeSet) :
    Z * supportSumF M C w wl D ≤
      supportSumF M (C+138) w wl (D ⊔ (⊤ : SimpleGraph V).subgraphOfAdj (H.adj_sub ha)) := by
  apply le_trans (mul_le_mul_of_nonneg_right (P.high ha) (supportSumF_nonneg _ _ _ _ L.nn _))
  apply graft_weight L.threshold L.nn L.sum hu _ he
  intro x y hxy hx
  exact P.low ha hxy (D.adj_sub hx).ne (fun h => he (h ▸ (show s(x,y) ∈ D.edgeSet from hx)))

def reward (F : Finset (Sym2 V)) (Z : ℝ) (high : Prop) (J : Support V) :=
  if high ∧ rk F J = 0 then Z*Z else Z

structure Grown (H D J : Support V) (F : Finset (Sym2 V)) (Z M C : ℝ) (high : Prop)
    (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ) : Prop where
  connected : J.Connected
  original : J.edgeSet \ H.edgeSet = D.edgeSet
  size : J.edgeSet.ncard ≤ D.edgeSet.ncard + 2
  rank : rk F J ≤ rk F D + 2
  price : reward F Z high J * supportSumF M C w wl D ≤ supportSumF M (C+276) w wl J

variable {high : Prop}
include P L in
lemma double (hc : D.Connected) (hd : Disjoint H.edgeSet D.edgeSet)
    (ha : H.Adj u v) (hb : H.Adj x y) (hne : s(x,y) ≠ s(u,v)) (hu : u ∈ D.verts)
    (hx : x ∈ D.verts) :
    ∃ J, Grown H D J F Z M C high w wl := by
  let A : Support V := D ⊔ (⊤ : SimpleGraph V).subgraphOfAdj (H.adj_sub ha)
  let J : Support V := A ⊔ (⊤ : SimpleGraph V).subgraphOfAdj (H.adj_sub hb)
  have ea : A.edgeSet = insert s(u,v) D.edgeSet := touch_edges29 _ _
  have eb : J.edgeSet = insert s(x,y) A.edgeSet := touch_edges29 _ _
  have na : s(u,v) ∉ D.edgeSet := Set.disjoint_left.mp hd ha
  have nb : s(x,y) ∉ A.edgeSet := by
    rw [ea,mem_insert_iff]
    exact not_or.mpr ⟨hne,Set.disjoint_left.mp hd hb⟩
  have xa : x ∈ A.verts := (show D ≤ A from le_sup_left).1 hx
  have ca : A.Connected := touch_conn29 _ hc hu _
  refine ⟨J,touch_conn29 _ ca xa _,?_,?_,?_,?_⟩
  · rw [eb,ea]
    ext z
    simp only [Set.mem_sdiff,mem_insert_iff]
    have a : s(u,v) ∈ H.edgeSet := ha
    have b : s(x,y) ∈ H.edgeSet := hb
    have nz : z ∈ D.edgeSet → z ∉ H.edgeSet := fun hz => Set.disjoint_left.mp hd.symm hz
    grind
  · rw [eb,Set.ncard_insert_of_notMem nb,ea,Set.ncard_insert_of_notMem na]
  · have pa := graft_rank hc hu (H.adj_sub ha) na (P.free ha)
    have pb := graft_rank ca xa (H.adj_sub hb) nb (P.free hb)
    change rk F A = _ at pa
    change rk F J = _ at pb
    split at pa <;> split at pb <;> omega
  · have hZ : 0 ≤ Z := le_trans zero_le_one L.unit
    have hz : reward F Z high J ≤ Z*Z := by
      unfold reward
      split
      · exact le_rfl
      exact le_mul_of_one_le_right hZ L.unit
    have ha' : Z * supportSumF M C w wl D ≤ supportSumF M (C+138) w wl A :=
      one_edge P L ha hu na
    apply le_trans (mul_le_mul_of_nonneg_right hz (supportSumF_nonneg _ _ _ _ L.nn _))
    rw [mul_assoc,show C+276=C+138+138 by ring]
    exact (mul_le_mul_of_nonneg_left ha' hZ).trans (one_edge P L hb xa nb)

end
end NewtonI.Append

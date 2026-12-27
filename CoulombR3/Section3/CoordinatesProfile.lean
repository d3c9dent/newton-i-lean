import CoulombR3.Section3.CoordinatesOrder
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Sync Section2.Reduction Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 4000000
variable {n : ℕ} {P : GroupSystem n}
theorem limits_of_selection {m g k : ℕ} {B : ExtendedBackground} {p : LocalTestParams}
    {A ε C d δ α b₀ : ℝ} (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (np : 1 < P.N)
    (localData : PhysicalLocalConclusion P B p A ε C d)
    {D : SimpleGraph (Fin n)} (H : ConnStampedSubgraph D (Fin m))
    (F : Finset (Sym2 (Fin n))) (rank : stampedRank F H.1 < g)
    (M : SimpleGraph H.1.sub.verts) (sub : M ≤ H.1.sub.coe)
    (fuse : ∀ u v, M.Adj u v →
      (labels hn hc s(u.val,v.val)).initialScale ≤ P.N^(-(1/3:ℝ)+p.nu))
    (hd : 0 < δ) (hs : δ < 1/10) (_hp : 0 < α)
    (γ β : ℕ → ℝ) (sc : ∀ i, i < 2*g → 0 < γ i ∧ γ i < α ∧ b₀ ≤ β i ∧
      0 < β i ∧ β i < p.lam/10 ∧ size g (β i) ≤ k)
    (tree : ∀ J : D.Subgraph, J.Connected → J.coe.IsAcyclic → J.edgeSet.ncard ≤ k →
      ∏ e ∈ Reduction.edges J, Reduction.mass B.T B.Tbar A (labels hn hc e) ≤ P.N^(1+δ))
    (safe : ∀ i, i < 2*g → ¬ Test (· < ·) ⊤
      (fun e => edgeQ (labels hn hc e) B.T B.Tbar A P.t₁)
      (fun e => Reduction.mass B.T B.Tbar A (labels hn hc e))
      (size g (β i)) (P.N^(-γ i)) (P.N^(β i)) (P.N^(-(2*γ i)))) :
    let w := fun e => Reduction.mass B.T B.Tbar A (labels hn hc e)
    let W := w ∘ embedEdge H.1.sub
    let Q := (fun e => edgeQ (labels hn hc e) B.T B.Tbar A P.t₁) ∘ embedEdge H.1.sub
    let G := H.1.sub.coe
    let a := fun i => P.N^(-γ i)
    let b := fun i => P.N^(β i)

    Replay.Limits G M W Q P.N δ g k a b γ β ∧ Peak G M W ∧
    (∀ e ∈ M.edgeSet, P.N^(2*p.lam) < W e) := by
  intro w W Q G a b
  have c : G.Connected := (show H.1.sub.Connected from H.2).coe
  have rk : graphNullity G < g := by
    apply lt_of_le_of_lt _ rank
    unfold graphNullity
    rw [card_connectedComponent_eq_one_iff.mpr c]
    unfold G stampedRank edgeCount vertexCount
    rw [coe_edgeSet_ncard,Nat.card_coe_set_eq]; omega
  obtain ⟨mt,peak,heavy,_⟩ := physical_selected hn hc np localData H F rank M sub fuse none a b
  have l := p.hlam_lt
  norm_num at l
  have upper (i) (hi : i < 2*g) : β i < 1 ∧ β i ≤ 2*p.lam := by
    have t := (sc i hi).2.2.2.2.1
    constructor <;> linarith [p.hlam_pos]
  have hk (i) (hi : i < 2*g) : 8 ≤ k ∧ ⌈2/β i⌉₊+1 ≤ k := by
    obtain ⟨_,_,_,bp,_,sz⟩ := sc i hi
    have bu := (upper i hi).1
    have t : (1:ℝ) ≤ ((g:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) g]
    have z : 2/β i + 8 ≤ 10^4*((g:ℝ)+1)^2/β i := by
      apply (le_div_iff₀ bp).mpr
      rw [add_mul,div_mul_cancel₀ _ bp.ne']; linarith
    have r := z.trans (Nat.le_ceil _)
    have u : (8:ℝ) ≤ (size g (β i) : ℝ) := le_trans (by linarith [show 0 < 2/β i by positivity]) r
    have v : (⌈2/β i⌉₊ : ℝ) + 1 ≤ (size g (β i) : ℝ) :=
      le_trans (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2/β i by positivity)]) r
    constructor
    · exact le_trans (by exact_mod_cast u) sz
    exact le_trans (by exact_mod_cast v) sz
  have profile : Profile G M W Q g P.N δ a b γ β := by
    intro i hi
    obtain ⟨ap,_,_,bp,_,_⟩ := sc i hi
    obtain ⟨bu,bl⟩ := upper i hi
    refine ⟨bp,bu,rfl,Real.rpow_le_rpow_of_exponent_le np.le (by linarith : -γ i ≤ β i),
      fun e he => lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le np.le bl) (heavy e he),?_⟩
    apply pull_scale (G:=D) (w:=w) (q:=fun e => edgeQ (labels hn hc e) B.T B.Tbar A P.t₁) _ H.1.sub
    refine ⟨fun J co ac sz => tree J co ac (sz.trans (hk i hi).2),?_⟩
    rintro ⟨C,l,n,z,t⟩
    apply safe i hi
    refine ⟨C,loop_mono le_top l,n,z,?_⟩
    rcases t with u|⟨J,c,m,r,j,f⟩
    · exact .inl u
    exact .inr ⟨asSub le_top J,⟨c.coe⟩,m,r,j,f⟩

  exact ⟨⟨np,hd,hs,sub,mt,rk,fun i hi => (sc i hi).2.2.2.2.2,profile⟩,peak,heavy⟩

end
end CoulombR3.Section3.Coordinates

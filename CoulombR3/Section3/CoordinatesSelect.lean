import CoulombR3.Section3.CoordinatesShape
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Exterior Repeat
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n}
  {K g R : ℕ} {α ε δ ζ d Z A β γ C c : ℝ} {ν : ℕ → ℝ}
  {B : ExtendedBackground} {p : LocalTestParams} {f : Sym2 (Fin n) → LocalEdge P}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}

def ChosenGraph (B : ExtendedBackground) (A : ℝ) (K g R : ℕ) (δ α ε ζ d Z : ℝ)
    (ν : ℕ → ℝ) (H : Full n) (f : Sym2 (Fin n) → LocalEdge P) :=
  Selected K g R δ α ε ζ d Z n (Pins.actualF f ν) H (total B A f) (stamps B A f)

lemma edge_count (H : Full n) : (edges H.coe).card = H.edgeSet.ncard := by
  rw [← coe_edgeSet_ncard H]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i; exact edges_iff

theorem graph_size (nn : 1 < (n:ℝ)) (dp : 0 < d)
    (s : ChosenGraph B A K g R δ α ε ζ d Z ν H (labels hn hc)) :
    ((edges H.coe).card:ℝ) ≤ 100*d*Real.log n := by
  obtain ⟨_,J,rfl,_,_,h,_⟩ := s
  have e := (div_le_iff₀ (mul_pos dp (Real.log_pos nn))).mp (max_le_iff.mp h).1
  rw [edge_count,mul_assoc]
  exact e

theorem pair_count {u : ℝ} (a : 1 ≤ P.N) (v : u ≤ ν 0)
    (s : ChosenGraph B A K g R δ α ε ζ d Z ν H (labels hn hc)) :
    (edges (Pins.pairs H (labels hn hc) u)).card ≤ g := by
  obtain ⟨_,J,rfl,_,rk,_⟩ := s
  let X := J.1.sub
  let E := edges (Pins.pairs X (labels hn hc) u)
  have e : (E.image (Reduction.Blocks.embedEdge X) : Set (Sym2 (Fin n))) ⊆
      (X.edgeSet ∩ (Pins.actualF (labels hn hc) ν : Set (Sym2 (Fin n)))) := by
    intro i m
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp m
    have inside := edges_iff.mp h
    have sub := embedded (H:=X) (e:=j)
      (edges_iff.mpr (edgeSet_mono (show Pins.pairs X (labels hn hc) u ≤ X.coe from deleteEdges_le _) inside))
    exact ⟨sub,Pins.actualF_of_small _ sub
      ((pair_low (H:=X) (hn:=hn) (hc:=hc) (v:=u) (e:=j) rfl inside).trans (Real.rpow_le_rpow_of_exponent_le a (add_le_add le_rfl v)))⟩
  have z := (Set.ncard_le_ncard e).trans_lt (Pins.distinguished_small J rk)
  rw [Set.ncard_coe_finset,Finset.card_image_of_injective _ (Reduction.Blocks.embed_inj X)] at z
  exact z.le

end
end CoulombR3.Section3.Coordinates

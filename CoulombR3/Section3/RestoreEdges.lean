import CoulombR3.Section3.RestorePairwise
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

variable {i₀ j₀ l : Fin n} {s t₀ u : ℝ}

variable {η : ℝ} {S : Finset (Fin n)}

def row (H : Full n) (i : Fin n) := Finset.univ.filter fun j => H.Adj i j
lemma in_row : j₀ ∈ row H i₀ ↔ H.Adj i₀ j₀ := by simp [row]
lemma self_out : i₀ ∉ row H i₀ := fun h => (in_row.mp h).ne rfl
lemma count_row (H : Full n) (i : Fin n) : (row H i).card ≤ (edges H.coe).card := by
  rw [edge_count,Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  apply Finset.card_le_card_of_injOn (fun j => s(i,j))
  · intro j h
    exact (Set.toFinite _).mem_toFinset.mpr (show s(i,j) ∈ H.edgeSet from in_row.mp h)
  intro j _ l _ h
  rcases Sym2.eq_iff.mp h with h|h <;> grind

lemma price_eq (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (B : ExtendedBackground) (A : ℝ)
    (ne : i₀ ≠ j₀) :
    weight B A (labels hn hc s(i₀,j₀)) = bulkWeight P B.T A i₀ j₀ := by
  unfold weight
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i₀,j₀) (by simpa using ne)) with h|h
  · rw [h.1,h.2]; rfl
  rw [h.1,h.2]
  exact bulkWeight_symm P B.T A _ _

lemma physical_price (x : w.Prefixes B A P) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (ap : 0 < A) (ne : i₀ ≠ j₀) :
    Pins.weight B A (labels hn hc s(i₀,j₀)) = bulkWeight P B.T A i₀ j₀ := by
  have m : 3 ≤ P.N := by rw [(physical x.first).size]; exact_mod_cast hn
  exact (omega_weight x.first m ap _).trans (price_eq hn hc B A ne)

def Boundary (w : Coordinates.Range) (B : ExtendedBackground) (A D Z ε : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n} {H : Full n} (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    w.Prefixes B A P → w.Selected B A ε D Z H (labels hn hc) →
    ∀ i ∈ H.verts, untouched w B A (2*ε) P i (row H i)

lemma boundary (B : ExtendedBackground) (e : w.Tiny ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ A : ℝ, 0 < A →
      ∀ᶠ n : ℕ in atTop, Boundary w B A D Z ε n := by
  filter_upwards [boundary_paper29 w.hk w.hd (w.hd'.trans w.hu) w.ha e.1 w.ar] with Z cost
  intro D dp A ap
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (cost D dp)]
    with n b P H h hc p sel i hi j ne out
  have nn : (3:ℝ) ≤ n := by exact_mod_cast h
  have n1 : 1 < (n:ℝ) := by linarith
  let f := labels h hc
  obtain ⟨u,v,l⟩ := Exterior.physical_weights p.first nn ap f
  obtain ⟨_,J,rfl,pos,rk,sz,budget⟩ := sel
  have t := (b (Pins.actualF f w.ν) (Real.rpow_pos_of_pos (by linarith) w.ζ)
    (total B A f) u (stamps B A f) v l J pos rk sz budget).2 s(i,j)
    ⟨fun a => out (in_row.mpr a),i,j,rfl,hi,ne⟩
  rw [← price_eq h hc B A ne]
  by_cases a : ∀ x ∈ s(i,j), x ∈ J.1.sub.verts
  · have m := t.1 a
    have α := w.ha
    exact ((min_le_iff.mp m).resolve_right
      (Real.rpow_lt_rpow_of_exponent_lt n1 (by linarith [e.zeta])).not_ge).trans
      (Real.rpow_le_rpow_of_exponent_le n1.le (by linarith))
  exact t.2 a

end
end CoulombR3.Section3.Restoration

import CoulombR3.Section3.WindowTreeClaim
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

variable {u₁ u₂ : Core a.q a.J}
    (el : label a.q u₁.val = name e) (fl' : label a.q u₂.val = name f)
    (root : a.ξ.val.val = e.left)
    (tab : Pins.Timetable P B U r.base A d bM)
    {req : Pins.Request n} (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed)
    (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)
variable (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)
    (level : e.initialScale ≤ Q)

lemma start_edge (ne : o ≠ v) (p : G.Reachable o v) : ∃ j, G.Adj o j := by
  obtain ⟨w⟩ := p
  cases w with
  | nil => exact False.elim (ne rfl)
  | cons h _ => exact ⟨_,h⟩

lemma vertex_adj {j : Sym2 (Fin n)} (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (a₀ : ¬j.IsDiag) (t : e.left ∈ j ∨ e.right ∈ j) (ne : j ≠ name e) : e.Adj (labels hn hc j) := by
  refine ⟨fun h => ne ((labels_spec hn hc j a₀).symm.trans
    (congrArg name h.symm)),?_⟩
  have eq := labels_spec hn hc j a₀
  rw [←eq] at t
  simp only [Sym2.mem_iff] at t
  tauto

include num vc hit pair in
lemma present_main (ap : 0 < A) : name e ∈ keptSet a := by
  obtain ⟨j,hj,eq⟩ := upEdge pair.first
  induction j using Sym2.ind with
  | _ x y =>
    let w := (Section3.total B A (labels hn hc) ∘ embedEdge H) ∘ embedEdge a.J
    have z : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have top : coarse r H a.mode < 3/10 := by
      have u := num.high a
      norm_num [mu₁] at u
      linarith [num.pos]
    have adj : (Specification.weak a.J.coe w ((n:ℝ)^((3:ℝ)/10))).Adj x y :=
      ⟨hj,by change _ ≤ Section3.total B A (labels hn hc) (imageEdge a s(x,y))
             rw [eq,name_cost];exact hit.big⟩
    obtain ⟨u,h⟩ := start_edge adj.ne (Specification.connect inf_le_left (vc.threshold ap)
      (Real.rpow_lt_rpow_of_exponent_lt z top) adj.reachable)
    have w₀ := downEdge (a:=a) (j:=s(x,u)) h.1
    by_cases k₀ : imageEdge a s(x,u) = name e
    · rwa [k₀] at w₀
    have nd : ¬ (imageEdge a s(x,u)).IsDiag := by
      change ¬s(x.val.val,u.val.val).IsDiag
      exact fun g => h.ne (Subtype.ext (Subtype.ext (Sym2.mk_isDiag_iff.mp g)))
    have m : e.left ∈ imageEdge a s(x,u) ∨ e.right ∈ imageEdge a s(x,u) := by
      change s(x.val.val,y.val.val) = s(e.left,e.right) at eq
      change e.left ∈ s(x.val.val,u.val.val) ∨ e.right ∈ s(x.val.val,u.val.val)
      rcases Sym2.eq_iff.mp eq with q|q
      · rw [←q.1];simp
      rw [←q.1];simp
    have d₀ := vertex_adj hn hc nd m k₀
    have y₀ : (n:ℝ)^((3:ℝ)/10) ≤ (n:ℝ)^p.lamStar := h.2.trans (hit.low _ d₀)
    have t := p.hlamStar_lt
    norm_num at t
    exact False.elim ((Real.rpow_lt_rpow_of_exponent_lt z (by linarith : p.lamStar < 3/10)).not_ge y₀)

end
end CoulombR3.Section3.WindowTest

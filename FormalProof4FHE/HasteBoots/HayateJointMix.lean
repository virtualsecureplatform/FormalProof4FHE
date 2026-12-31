module
public import FormalProof4FHE.HasteBoots.HayateJointTapes

@[expose] public section
/-! A successful mixed claim determines all row targets outside two small
sets. The first set is fixed before the point tape is drawn. The second
is fixed after the answers and before drawing the full vector of scales. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] [Fintype I] [Fintype J] [Fintype E] {m t n : ℕ}
variable (C : I → (J → E) →ₗ[E] E) (A : ℕ) (e : J → Bits m)
    (y : I → Scales n E) (w : J → E) (v : Scales n E)
local notation "q" => Fintype.card E

def candidates := near univ (bundle C) A y

def accurate (z : Tape m t E) (r : Fin t → Scales n E) (a : J → Scales n E) :=
  a ∈ candidates C A y ∧ read e z a = r ∧ (∀ i, dot w (fun j => a j i) = v i)

def mixed (z : Tape m t E) (r : Fin t → Scales n E) (b : Scales n E) :=
  Leaf C A e z (fun j => dot b (y j)) (fun u => dot b (r u)) w (dot b v)

omit [Fintype E] in
theorem initial {z : Tape m t E} {r : Fin t → Scales n E} {b : Scales n E}
    (h : mixed C A e y w v z r b) :
    feasible C A (tests e w z) y (replies r v) 0 b := by
  obtain ⟨a,agree,pts,wt⟩ := h
  let a' : J → Slots n → E := fun j i => i.elim (a j) (fun _ => 0)
  refine ⟨a',?_,agree.trans (card_le_card ?_)⟩
  · funext u i
    cases i with
    | none =>
      change tests e w z u a = dot b (replies r v u)
      cases u with
      | none => exact (target e w z a).trans wt
      | some u => exact pts u
    | some i =>
      change tests e w z u 0 = _
      simp [view]
  · intro j hj
    obtain ⟨hj,eq⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,?_⟩
    funext i
    cases i with
    | none => exact eq
    | some i =>
      change C j 0 = _
      simp [view]

theorem final {z : Tape m t E} {r : Fin t → Scales n E} {b : Scales n E}
    (h : feasible C A (tests e w z) y (replies r v) n b) :
    ∃ a, accurate C A e y w v z r a := by
  obtain ⟨a,obs,agree⟩ := h
  let a' : J → Scales n E := fun j i => a j (some i)
  have matchAt (u) (i : Fin n) :
      tests e w z u (fun j => a' j i) = replies r v u i :=
    (congrFun (congrFun obs u) (some i)).trans (ite_eq_left i.isLt)
  refine ⟨a',mem_filter.mpr ⟨mem_univ _,agree.trans (card_le_card ?_)⟩,?_,?_⟩
  · intro j hj
    obtain ⟨hj,eq⟩ := mem_filter.mp hj
    refine (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hj,?_⟩
    exact funext fun i => (congrFun eq (some i)).trans (ite_eq_left i.isLt)
  · exact funext fun u => funext fun i => matchAt (some u) i
  · exact fun i => (target e w z _).symm.trans (matchAt none i)

def clean (T D : ℕ) (z : Tape m t E) :=
  ¬heavy (crowdedLine e w C A y T) D z ∧
    ¬collides (read e z) (candidates C A y)

theorem pull {T D : ℕ} (cap : A ≤ Fintype.card I) (room : M I A ≤ T)
    (width : n*T*(2*D) ≤ q) (z : Tape m t E) (ok : clean C A e y w T D z)
    (r : Fin t → Scales n E) (no : ¬∃ a, accurate C A e y w v z r a) :
    size (mixed C A e y w v z r) * D ≤ Fintype.card (Scales n E) :=
  (Nat.mul_le_mul_right D (size_mono (fun _ => initial C A e y w v))).trans
    (few_mixes _ T D width ok.1 (feasible C A (tests e w z) y (replies r v))
      (line_few e w C A y T cap room z _) (fun _ h => no (final C A e y w v h)))

variable {L T D : ℕ}

theorem clean_bound (inj : Function.Injective e)
    (short : lists univ (fun j => bundle (R := Slots n) C j) A L)
    (rows : lists univ (fun j => bundle (R := Fin n) C j) A L)
    (large : 2 ≤ T)
    (lines : (q*L).choose 3 * m^t * (2*D * (2*D) * n) ≤ T.choose 2 * q^t)
    (pairsBound : L.choose 2 * m^t * (2*D) ≤ q^t) :
    size (fun z : Tape m t E => ¬ clean C A e y w T D z) * D ≤
      Fintype.card (Tape m t E) := by
  let X := heavy (crowdedLine (t := t) e w C A y T) D
  let Y := fun z : Tape m t E => collides (read e z) (candidates C A y)
  have bx : size X * (2*D) ≤ Fintype.card (Tape m t E) := by
    apply heavy_size
    intro i b
    rw [mul_assoc,mul_assoc,← mul_assoc (2*D)]
    exact scale Fintype.card_pos (Nat.choose_pos large)
      (line_size e w C A y T inj short i b) lines rfl
  have by' : size Y * (2*D) ≤ Fintype.card (Tape m t E) := by
    have bd := (pairs _ _ _ (separates_read (R := Fin n) (t := t) e inj)
      (candidates C A y)).trans
        (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (near_size (C := bundle C) rows y)))
    exact scale (H := 1) Fintype.card_pos (by decide)
      (by rw [mul_one]; exact bd) (by rw [one_mul]; exact pairsBound) rfl
  have union : size (fun z : Tape m t E => ¬clean C A e y w T D z) ≤ size X + size Y := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro z hz
    by_cases h : X z
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨mem_univ _,Classical.byContradiction fun hn => ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hz).2 ⟨h,hn⟩⟩))
  refine (Nat.mul_le_mul_right _ union).trans ?_
  rw [add_mul]
  rw [mul_left_comm] at bx by'
  omega

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

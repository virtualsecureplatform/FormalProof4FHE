module
public import FormalProof4FHE.HasteBoots.HayateJointDensity
public import FormalProof4FHE.HasteBoots.HayateSwitchSampling

@[expose] public section
/-! The line books depend only on the committed columns. Extra linear
observations, in particular the claimed weighted targets, do not
increase the kernel of the sampled reader. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] [Fintype J] {m t n : ℕ}
variable (e : J → Bits m) (w : J → E)

def tests (z : Tape m t E) : Option (Fin t) → (J → E) →ₗ[E] E
  | none => ∑ j, w j • LinearMap.proj j
  | some u => point e (z u)

theorem target (z : Tape m t E) (a : J → E) :
    tests e w z none a = dot w a := by simp [tests,dot,LinearMap.sum_apply]

def replies (r : Fin t → Scales n E) (v : Scales n E) : Option (Fin t) → Scales n E
  | none => v
  | some u => r u

variable [Fintype I] [Fintype E] (C : I → (J → E) →ₗ[E] E) (A : ℕ)
    (y : I → Scales n E) (T : ℕ)
local notation "q" => Fintype.card E

theorem separates_tests {R : Type} (inj : Function.Injective e) :
    separates univ (fun z : Tape m t E => observeAll (R := R) (tests e w z)) (per m t q) := by
  intro d nd
  refine (card_le_card ?_).trans (separates_read (t := t) e inj d nd)
  intro z hz
  refine (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem_univ _,?_⟩
  funext u
  exact congrFun ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hz).2 (some u)

def crowdedLine (i : Fin n) (b : Scales n E) (z : Tape m t E) :=
  T.choose 2 ≤ (remaining
    (book univ (bundle C) A (fun j => view i.val b (y j)) (fun j => direction i (y j)))
    (observeAll (tests e w z))).card

theorem line_size {L : ℕ} (inj : Function.Injective e)
    (short : lists univ (fun j => bundle (R := Slots n) C j) A L)
    (i : Fin n) (b : Scales n E) :
    size (crowdedLine (t := t) e w C A y T i b) * T.choose 2 ≤
      (q*L).choose 3 * per m t q := by
  have bound := book_size (C := bundle C) short (fun j => view i.val b (y j))
    (fun j => direction i (y j))
  rw [mul_comm] at bound
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans
    ((triples _ _ _ (separates_tests (t := t) e w inj) _ (T.choose 2)).trans
      (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ bound)))
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩

theorem line_few (cap : A ≤ Fintype.card I) (room : M I A ≤ T)
    (z : Tape m t E) (ans : Option (Fin t) → Scales n E)
    (i : Fin n) (b : Scales n E)
    (light : ¬crowdedLine e w C A y T i b z)
    (no : ¬feasible C A (tests e w z) y ans (i.val+1) b) :
    size (fun x : E => feasible C A (tests e w z) y ans i.val (b + axis i x)) ≤ T := by
  refine line_bound A univ (bundle C)
    (fun j => view i.val b (y j)) (fun j => direction i (y j)) T
    (complete _ _ _ _ _) (by rwa [card_univ]) (by rw [card_univ]; exact room)
    (observeAll (tests e w z)) (lt_of_not_ge light)
    (fun u => view i.val b (ans u)) (fun u => direction i (ans u))
    (fun ⟨a,d,h⟩ => no (lift_axis C A _ y ans i b a d h)) _ ?_
  intro x hx
  obtain ⟨a,obs,agree⟩ := (mem_filter.mp hx).2
  refine ⟨a,?_,agree.trans (card_le_card ?_)⟩
  · funext u
    rw [obs]
    exact translate _ _ _ _ _
  · intro j hj
    obtain ⟨hj,eq⟩ := mem_filter.mp hj
    exact (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
      ⟨hj,eq.trans (translate _ _ _ _ _)⟩

omit [Field E] in
/-- Convert the per-vector kernel estimate to a fraction of point tapes. -/
theorem scale {u M H b B : ℕ} (pos : 0 < q) (hp : 0 < H)
    (le : u * H ≤ M * per m t q) (rate : M * m^t * B ≤ H * q^t)
    (eq : b = Fintype.card (Tape m t E)) : u * B ≤ b := by
  have loss : per m t q * q^t ≤ m^t * (q^m)^t := by
    rw [per,← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp (pow_pos pos t))
  calc
    _ = (u * H) * q^t * B := by ac_rfl
    _ ≤ M * per m t q * q^t * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
    _ ≤ M * (m^t * (q^m)^t) * B := by
      rw [mul_assoc M (per m t q)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ loss)
    _ = M * m^t * B * (q^m)^t := by ac_rfl
    _ ≤ H * q^t * (q^m)^t := Nat.mul_le_mul_right _ rate
    _ = b * (H * q^t) := by rw [mul_comm, eq]; simp [Tape]

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

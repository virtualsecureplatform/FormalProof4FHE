import FormalProof4FHE.LWE.GSWOneCircularDirectStar

/-! # A public row transformation controlled by one guessed bit -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (S : Groups n) (v : Fin n)
local notation "M" => errorCount g n p

def incident (c : Fin (columns g n)) : Option (Fin n × ZMod q) :=
  match (fullLayout g n).coordinate c with
  | none => none
  | some j =>
    let i := encryptedIndex g c
    let w := (fullLayout g n).weight c
    if i = v ∧ j ∈ S then some (j,w)
    else if j = v ∧ i ∈ S then some (i,w)
    else none

def edge : Fin M → Option (Fin n × ZMod q) := Fin.addCases (fun _ ↦ none) (incident g S v)

def reflect (a : Option (Fin n × ZMod q)) (x : ZMod q) := if a.isSome then -x else x

def tweak (b : Bool) (a : Option (Fin n × ZMod q)) (i : Fin n) : ZMod q :=
  match a with
  | none => 0
  | some (u,w) => (if i = v then w else 0) + (if b then if i = u then 2*w else 0 else 0)

def constant (b : Bool) (a : Option (Fin n × ZMod q)) : ZMod q :=
  match a with
  | none => 0
  | some (_,w) => if b then w else 0

def enlarge (s : Bits n) (b : Bool) := if b = s v then S else insert v S

omit [NeZero q] in
theorem local_phase (s : Bits n) (b : Bool) (u : Fin n) (w : ZMod q) :
    reflect (some (u,w)) (-(w * binaryEmbed s v * binaryEmbed s u)) +
      constant b (some (u,w)) -
      dotProduct (binaryEmbed s) (tweak v b (some (u,w))) =
    -(w * binaryEmbed s v * binaryEmbed s u) +
      (if b = s v then 0 else w * sign s v * sign s u) := by
  cases b <;> cases hv : s v <;> cases hu : s u <;>
    simp [reflect, constant, dotProduct, tweak, mul_add, mul_ite, Finset.sum_add_distrib,
      binaryEmbed, sign, hv, hu] <;> ring

theorem clean_pair (s : Bits n) (c : Fin (columns g n)) (j : Fin n)
    (h : (fullLayout g n).coordinate c = some j) (hj : j ≠ encryptedIndex g c) :
    signal g p s ∅ (Fin.natAdd p c) =
      -((fullLayout g n).weight c * binaryEmbed s (encryptedIndex g c) * binaryEmbed s j) := by
  unfold signal
  erw [Pi.sub_apply, Pi.add_apply]
  simp [Layout.cross, Layout.affine, linear, quadratic, h, hj, dotProduct, vecMul,
    mulVec, mul_ite, offset]
  ring

theorem phase (hv : v ∉ S) (s : Bits n) (b : Bool) (c : Fin M) :
    reflect (edge g p S v c) (signal g p s S c) + constant b (edge g p S v c) -
      dotProduct (binaryEmbed s) (tweak v b (edge g p S v c)) =
        signal g p s (enlarge S v s b) c := by
  refine Fin.addCases (m := p) (n := columns g n) (fun j ↦ ?_) (fun k ↦ ?_) c
  · rw [public_zero, public_zero]
    simp [edge, reflect, constant, tweak, dotProduct]
  have he : edge g p S v (Fin.natAdd p k) = incident g S v k := by simp [edge]
  rw [he]
  cases hk : (fullLayout g n).coordinate k with
  | none =>
    rw [unchanged g p s S k (Or.inl hk), unchanged g p s (enlarge S v s b) k (Or.inl hk)]
    simp [incident, hk, reflect, constant, tweak, dotProduct]
  | some j =>
    by_cases hj : j = encryptedIndex g k
    · subst j
      rw [unchanged g p s S k (Or.inr hk), unchanged g p s (enlarge S v s b) k (Or.inr hk)]
      by_cases hi : encryptedIndex g k = v <;>
        simp [incident, hk, hi, hv, reflect, constant, tweak, dotProduct]
    have hf (T : Groups n) := sub_eq_iff_eq_add.mp (pair_shift g p s T k j hk hj)
    rw [hf S, hf (enlarge S v s b), clean_pair g p s k j hk hj]
    by_cases hi : encryptedIndex g k = v ∧ j ∈ S
    · simp only [incident, hk, ite_eq_left hi]
      rw [hi.1]
      by_cases hb : b = s v <;> simpa [enlarge, hb, hv, hi.2, add_comm] using
        local_phase v s b j ((fullLayout g n).weight k)
    by_cases hu : j = v ∧ encryptedIndex g k ∈ S
    · simp only [incident, hk, ite_eq_right hi, ite_eq_left hu]
      rw [hu.1]
      by_cases hb : b = s v <;> simpa [enlarge, hb, hv, hu.2, add_comm, mul_right_comm, mul_comm, mul_left_comm] using
        local_phase v s b (encryptedIndex g k) ((fullLayout g n).weight k)
    have ha : (encryptedIndex g k ∈ enlarge S v s b ∧ j ∈ enlarge S v s b) ↔
        (encryptedIndex g k ∈ S ∧ j ∈ S) := by
      unfold enlarge
      split <;> simp only [Finset.mem_insert]; grind
    simp [incident, hk, hi, hu, reflect, constant, tweak, dotProduct, ha]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip

import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryPublic

/-! # Search hardness with a vertex cover of the observed control products -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryControls
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k


local notation "q" => modulus k

local notation "L" => TopBit.length k
local notation "atRow" => TopBit.row k
local notation "H" => modulus k / 2

open IntervalCover.Circuit.Gates.Decode (unpack)



open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "S" => Circuit.wires k



open GSWQuadraticPreimageGSW
local notation "C" => columns (native k) N
local notation "V" => Fin N → R

def patch (a : Secret k) : Batch k :=
  (Matrix.of fun i ↦ Fin.addCases (fun _ ↦ 0) fun j : Fin C ↦
    ((quadratic (native k) N j *ᵥ binaryEmbed a) + (binaryEmbed a ᵥ* quadratic (native k) N j)) i,
    -cross k a)

theorem polar (A : Matrix (Fin N) (Fin N) R) (s a : V) :
    s ⬝ᵥ (A *ᵥ a + a ᵥ* A) + -(a ⬝ᵥ (A *ᵥ a)) + (s - a) ⬝ᵥ (A *ᵥ (s - a)) =
      s ⬝ᵥ (A *ᵥ s) := by
  rw [dotProduct_add,sub_dotProduct,mulVec_sub,dotProduct_sub,dotProduct_sub,
    dotProduct_comm s (a ᵥ* A),← dotProduct_mulVec]
  abel

theorem difference (s a : Secret k) :
    (applyShift k (patch k a) s).2 +
      Layout.cross (native k) N (publicSamples k) (binaryEmbed s - binaryEmbed a) = cross k s := by
  funext j
  change (binaryEmbed s ᵥ* (patch k a).1) j + (-cross k a j) +
    Layout.cross (native k) N (publicSamples k) (binaryEmbed s - binaryEmbed a) j = cross k s j
  unfold count at j
  refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) j
  · have hz (r : Fin N) : (patch k a).1 r (Fin.castAdd C i) = 0 :=
      by
        change Fin.addCases (motive := fun _ ↦ R) (fun _ ↦ 0) (fun j : Fin C ↦
          ((quadratic (native k) N j *ᵥ binaryEmbed a) + (binaryEmbed a ᵥ* quadratic (native k) N j)) r)
          (Fin.castAdd C i) = _
        rw [Fin.addCases_left]
    simp only [vecMul,hz,cross,Layout.cross,Fin.addCases_left]
    simp [dotProduct]
  have hh (r : Fin N) : (patch k a).1 r (Fin.natAdd (publicSamples k) l) =
      ((quadratic (native k) N l *ᵥ binaryEmbed a) +
        (binaryEmbed a ᵥ* quadratic (native k) N l)) r := by
        change Fin.addCases (motive := fun _ ↦ R) (fun _ ↦ 0) (fun j : Fin C ↦
          ((quadratic (native k) N j *ᵥ binaryEmbed a) + (binaryEmbed a ᵥ* quadratic (native k) N j)) r)
          (Fin.natAdd (publicSamples k) l) = _
        rw [Fin.addCases_right]
  simp only [vecMul,hh,cross,Layout.cross,Fin.addCases_right]
  exact polar k _ _ _

def take (T : Finset (Fin N)) (a : T → Bool) : Secret k :=
  fun i ↦ if h : i ∈ T then a ⟨i,h⟩ else false

def omitBits (T : Finset (Fin N)) (s : Secret k) : Secret k :=
  fun i ↦ if i ∈ T then false else s i

def menu (T : Finset (Fin N)) : Finset (Batch k) :=
  Finset.univ.image fun a ↦ patch k (take k T a)

theorem card (T : Finset (Fin N)) : (menu k T).card ≤ 2^T.card := by
  refine Finset.card_image_le.trans ?_
  simp

theorem decompose (T : Finset (Fin N)) (s : Secret k) :
    ∃ z ∈ menu k T, (applyShift k z s).2 + cross k (omitBits k T s) = cross k s := by
  let a : T → Bool := fun i ↦ s i
  refine ⟨patch k (take k T a),Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,?_⟩
  have he : (binaryEmbed (omitBits k T s) : V) = binaryEmbed s - binaryEmbed (take k T a) := by
    funext i
    by_cases h : i ∈ T <;> simp [binaryEmbed,omitBits,take,a,h]
  unfold cross
  rw [he]
  exact difference k s _

def visible (T : Finset (Fin N)) (j : Fin M) : Prop :=
  active k j = false ∨ ∃ l : Fin C, j = Fin.natAdd (publicSamples k) l ∧
    (encryptedIndex (native k) l ∈ T ∨
      ∃ i ∈ T, (fullLayout (native k) N).coordinate l = some i)

theorem hidden (T : Finset (Fin N)) (s : Secret k) (j : Fin M) (h : visible k T j) :
    cross k (omitBits k T s) j = 0 := by
  rcases h with h | ⟨l,rfl,h⟩
  · exact inactive k _ _ h
  have hz (i : Fin N) (hi : i ∈ T) : (binaryEmbed (omitBits k T s) : V) i = 0 := by
    simp [binaryEmbed,omitBits,hi]
  rw [cross,Layout.cross,Fin.addCases_right,dotProduct]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  unfold quadratic
  split
  · simp
  next i hi =>
    split
    · simp
    split
    next hr =>
      split
      next hu =>
        rcases h with he | ⟨a,ha,hh⟩
        · rw [hr,hz _ he,zero_mul]
        rw [hi] at hh
        rw [hu,Option.some.inj hh,hz _ ha,mul_zero,mul_zero]
      simp
    simp

def Reads (T : Finset (Fin N)) (f : Guess k) : Prop :=
  ∀ (x y : Batch k), x.1 = y.1 → (∀ j, visible k T j → x.2 j = y.2 j) →
    f (save x) = f (save y)

theorem covered (T : Finset (Fin N)) (f : Guess k) (h : Reads k T f) :
    BinaryAuxiliary.Covers k (menu k T) f := by
  intro x s
  obtain ⟨z,hz,he⟩ := decompose k T s
  have hh (j : Fin M) (hj : visible k T j) :
      (applyShift k z s).2 j = cross k s j := by
    have hv := congrFun he j
    rwa [Pi.add_apply,hidden k T s j hj,add_zero] at hv
  refine ⟨z,hz,(hh j₀ (.inl (public_untouched k _))).trans (BinaryAuxiliary.atFirst k s),
    h _ _ rfl ?_⟩
  intro j hj
  simp only [Prod.snd_add,Pi.add_apply,hh j hj]

theorem secure (hl : Hard dimension) (P Q : Polynomial ℕ)
    (G : ∀ j, BinarySearch.Solver j) (T : ∀ j, Finset (Fin (dimension j)))
    (hg : ∀ j i, Builds (Circuit.wires j) {fun v ↦ G j v i} (P.eval j))
    (ht : ∀ᶠ j in Filter.atTop, 2^(T j).card ≤ Q.eval j)
    (hr : ∀ j, Reads j (T j) (BinarySearch.project j (G j))) :
    negligible (fun j ↦ ENNReal.ofReal (BinarySearch.success j (G j))) := by
  refine BinaryAuxiliary.full (P := P) (fun j ↦ menu j (T j)) Q hl ?_ G hg
    (fun j ↦ covered j _ _ (hr j))
  filter_upwards [ht] with j hj
  exact (card j (T j)).trans hj

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryControls

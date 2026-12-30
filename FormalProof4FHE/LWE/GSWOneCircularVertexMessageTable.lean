import FormalProof4FHE.LWE.GSWOneCircularRelativeHintSecurity

/-! # Binary vertex messages with one choice of endpoint per pair -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VertexMessage
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstParity (given)

open SignedError (symmetric)
open PairSyndrome (cut hint pad)

open EdgeReflection (reflect)

open ShiftSecret (stars)

open UnaryHint (Unary outside marks constant_outside)
open Restriction (join)

/-! ## One binary message per vertex in the reflected triangular table -/

section

variable (k : ℕ)
local notation "H" => (2 : ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
  width (FreeSet.index k)/3)
local notation "Tr" => IntervalTriangle.Table k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "coin" => ($ᵗ IntervalTriangle.Table k)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "g" => PairSyndrome.halfStep k
local notation "Z" => IntervalOrdinary.correction k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "I" => Fin (aux k)
local notation "zeroes" => (fun _ : Fin (Nat.choose (aux k) 2) ↦ false)

def owner (a : Rows) (c : Col) : I :=
  if a c then (Half.pair c).1 else (Half.pair c).2

def other (a : Rows) (c : Col) : I :=
  if a c then (Half.pair c).2 else (Half.pair c).1

def discrepancy (a : Rows) (s r : Ks) : Rows := fun c ↦ s (owner k a c) ^^ r (owner k a c)

def signal (a : Rows) (s r : Ks) : Tag := fun c ↦
  g * (binaryEmbed r (owner k a c) - binaryEmbed s (owner k a c)) -
    H * binaryEmbed r (owner k a c) * binaryEmbed s (other k a c)

theorem exact (a : Rows) (s r : Ks) :
    HintPattern.tags k (discrepancy k a s r) s = signal k a s r := by
  funext c
  rw [HintPattern.tags,PairSyndrome.linear]
  cases ha : a c <;> cases h₁ : s (Half.pair c).1 <;> cases h₂ : s (Half.pair c).2 <;>
    simp [signal,← PairSyndrome.twice,discrepancy,hint,cut,pad,owner,other,binaryEmbed,ha,h₁,h₂] <;>
      split_ifs <;> simp_all <;> ring

def sample (a : Rows) (s r : Ks) : ProbComp Tr := given sym (fun _ ↦ signal k a s r) s

theorem changed (a : Rows) (s r : Ks) (F : Test) :
    score (sample k a s r) F = score (given sym Z s) (F ∘ reflect k (discrepancy k a s r)) := by
  rw [HintPattern.law,TapePrivacy.score_eq,sample,TapePrivacy.score_eq,exact]

theorem original (a : Rows) (s : Ks) :
    signal k a s s = Z s := by
  rw [← exact]
  have he : discrepancy k a s s = zeroes := by funext c; simp [discrepancy]
  funext c
  rw [he,HintPattern.entry]
  rfl

theorem identical (a : Rows) (s : Ks) (F : Test) :
    score (sample k a s s) F = score (given sym Z s) F := by
  rw [sample,TapePrivacy.score_eq,TapePrivacy.score_eq,original]

def flip (s : Ks) : (Ks) ≃ (Ks) where
  toFun x i := s i ^^ x i
  invFun x i := s i ^^ x i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem offset (a : Rows) (s x : Ks) :
    discrepancy k a s (flip k s x) = stars k ∅ a x zeroes := by
  funext c
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  cases ha : a (Triangle.rank i j h) <;>
    simp [discrepancy,owner,stars,FixedBlock.stays,ShiftSecret.coin,ha,flip]

end

/-! ## A condition on the message at the owner and the bit at the other endpoint -/

section

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "coin" => ($ᵗ IntervalTriangle.Table k)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "I" => Fin (aux k)
local notation "zeroes" => (fun _ : Fin (Nat.choose (aux k) 2) ↦ false)
local notation "Msg" => Bits (aux k) → Bits (aux k)

def bits (a : Rows) (f : Msg) (s : Ks) : Rows :=
  fun c ↦ f s (owner k a c) ^^ s (other k a c)

theorem marks_eq (a : Rows) (f : Msg) (s : Ks) :
    marks k (bits k a f) s zeroes = hint k s (discrepancy k a s (f s)) := by
  funext c
  cases ha : a c <;> simp [marks,bits,owner,other,hint,discrepancy,cut,pad,ha]
  all_goals cases s (Half.pair c).1 <;> cases s (Half.pair c).2 <;> simp

noncomputable def gap (a : Rows) (F : Test) (s r : Ks) :=
  |score (sample k a s r) F - score coin F|

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (b' : Bits v)
local notation "key" x:arg => join e Bool (x,b')

theorem split (a : Rows) (f : Msg) (F : Test) :
    (𝔼 x, gap k a F (key x) (f (key x))) =
      UnaryHint.errorAt k e b' (bits k a f) (SingleHint.read k F) zeroes := by
  have he : score coin (SingleHint.read k F zeroes) = score coin F := SignedError.uniform _ _ _
  simp only [gap,changed,EdgeReflection.law,UnaryHint.errorAt,marks_eq,he]

theorem constant (a : Rows) (r : Ks) :
    Unary k e b' (bits k a (fun _ ↦ r)) := by
  exact fun c ↦ ⟨other k a c,fun z ↦ r (owner k a c) ^^ z,fun _ ↦ rfl⟩

def Separated (a : Rows) (f : Msg) :=
  ∀ c : Col, (∃ r, ∀ x, f (key x) (owner k a c) = r) ∨
    ((other k a c) ∈ outside k e ∧ ∃ (i : I) (p : Bool → Bool),
      ∀ x, f (key x) (owner k a c) = p ((key x) i))

theorem separated {a : Rows} {f : Msg} (hs : Separated k e b' a f) :
    Unary k e b' (bits k a f) := by
  intro c
  rcases hs c with ⟨r,h⟩|⟨ho,i,p,h⟩
  · exact ⟨other k a c,fun z ↦ r ^^ z,fun x ↦ by simp [bits,h]⟩
  obtain ⟨z,hz⟩ := constant_outside k e b' ho
  exact ⟨i,fun y ↦ p y ^^ z,fun x ↦ by simp [bits,h,hz]⟩

noncomputable def choice : Rows := fun c ↦ decide ((Half.pair c).1 ∉ outside k e)

def route (π : I → I) (p : I → Bool → Bool) : Msg := fun s i ↦ p i (s (π i))

theorem routing (π : I → I) (p : I → Bool → Bool)
    (hπ : ∀ i, i ∉ outside k e → π i ∈ outside k e) :
    Unary k e b' (bits k (choice k e) (route k π p)) := by
  apply separated
  intro c
  by_cases hi : (Half.pair c).1 ∈ outside k e
  · right
    exact ⟨by simp [choice,other,hi],π (owner k (choice k e) c),p (owner k (choice k e) c),
      fun _ ↦ rfl⟩
  left
  obtain ⟨z,hz⟩ := constant_outside k e b' (hπ _ hi)
  exact ⟨p (Half.pair c).1 z,fun x ↦ by simp [choice,owner,hi,route,hz]⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.VertexMessage

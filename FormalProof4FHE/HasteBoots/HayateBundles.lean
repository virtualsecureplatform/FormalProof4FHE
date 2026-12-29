module
public import FormalProof4FHE.HasteBoots.HayateWhir
public import FormalProof4FHE.HasteBoots.HayateEta

@[expose] public section
/-!
# Lists on a common set of Reed–Solomon positions

The list depends on the received rows and the code parameters only.
Packing all rows over a rational function field gives the same list
bound as for a single row, even for an unbounded number of rows.
-/
namespace FormalProof4FHE.HasteBoots.HayateBundles

open HayateGoldSix (K)
open HayateRounds (Checked)
open HayateCandidates
open HayateProfiles (root)
open WhirCounting (Close)
open WhirJointList (Common)
open WhirAgreement (matchesAt)
open WhirCosetEvaluation (domain)
open Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

abbrev Tuple (r : ℕ) := Fin r → K[X]
abbrev Matrix (n r : ℕ) := Fin r → Fin n → K

structure Code (n d : ℕ) where
  agr : ℚ
  check : Checked n (2^d) agr
  xs : Fin n → K
  inj : Function.Injective xs

namespace Code
variable {n d r : ℕ} (a : Code n d)

abbrev threshold := a.check.cert.A

def common (ys : Matrix n r) : Tuple r → Prop := Common (2^d) a.threshold a.xs ys

def close (y : Fin n → K) := Close (2^d) a.threshold a.xs y

theorem list_bound (ys : Matrix n r) (s : Finset (Tuple r))
    (near : ∀ v ∈ s, a.common ys v) : s.card ≤ 2^35 := by
  let : CharP (WhirJointList.E K) NativeFields.goldilocksModulus :=
    charP_of_injective_ringHom (WhirJointList.embed (F := K)).injective _
  rw [← card_image_of_injective s WhirJointList.inj]
  apply a.check.list_bound (WhirJointList.embed ∘ a.xs)
    (fun j => WhirJointList.pack (fun i => ys i j)) (WhirJointList.embed.injective.comp a.inj)
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  exact WhirJointList.close (by positivity) (near v hv)

theorem lists (ys : Matrix n r) :
    ∃ s : Finset (Tuple r), s.card ≤ 2^35 ∧ ∀ v, v ∈ s ↔ a.common ys v :=
  HayateOod.finite_book _ (a.list_bound ys)

def list (ys : Matrix n r) := (a.lists ys).choose

theorem mem (ys : Matrix n r) (v : Tuple r) : v ∈ a.list ys ↔ a.common ys v :=
  (a.lists ys).choose_spec.2 v

theorem length (ys : Matrix n r) : (a.list ys).card ≤ 2^35 := (a.lists ys).choose_spec.1

theorem entries (y : Fin n → K) :
    ∃ s : Finset K[X], s.card ≤ 2^35 ∧ ∀ v, v ∈ s ↔ a.close y v :=
  HayateOod.finite_book _ (a.check.list_bound _ _ a.inj)

def book (y : Fin n → K) : Book d :=
  ⟨(a.entries y).choose, (a.entries y).choose_spec.1,
    fun p hp => (((a.entries y).choose_spec.2 p).mp hp).1⟩

theorem member (y : Fin n → K) (p : K[X]) : p ∈ (a.book y).list ↔ a.close y p :=
  (a.entries y).choose_spec.2 p

theorem many {y : Fin n → K} {p : K[X]} (hp : p ∈ (a.book y).list) :
    p.natDegree < 2^d ∧ a.threshold ≤ (matchesAt a.xs y p).card := by
  obtain ⟨deg,s,sz,h⟩ := (a.member _ _).mp hp
  exact ⟨deg,sz.trans (card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ _, h j hj⟩))⟩

def collision (ys : Matrix n r) :=
  HayateOod.ambiguous (a.common ys) (fun v z i => (v i).eval z)

theorem collisions (ys : Matrix n r) :
    2 * (univ.filter (a.collision ys)).card ≤ 2^d * (2^35)^2 := by
  apply HayateOod.pairs _ _ (a.list_bound ys)
  intro u v hu hv ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact ⟨u i,v i,hu.1 i,hv.1 i,hi,fun _ e => congrFun e i⟩

variable {b k : ℕ} {agr : ℚ}

def fromParams (p : HayateFold.Params b k d agr) : Code (2^(b+k)) (d+k) :=
  ⟨_,p.check,domain (root (b+k)) (b+k),distinct p⟩

theorem source_eq (p : HayateFold.Params b k d agr) (v : Word b k) :
    (fromParams p).book (flat v) = source p v := by
  have same : ((fromParams p).book (flat v)).list = (source p v).list := by
    ext q
    rw [member,mem_source]
    rfl
  exact congr_of_list same
where
  congr_of_list {a b : Book (d+k)} (h : a.list = b.list) : a = b := by
    cases a
    cases b
    congr

end Code

end
end FormalProof4FHE.HasteBoots.HayateBundles

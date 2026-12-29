module
public import FormalProof4FHE.HasteBoots.HayateBookOrigin
public import FormalProof4FHE.HasteBoots.HayateStatementPair

@[expose] public section
/-!
# A public statement cannot change between draws

The first occurrence on a shorter page remains at the same position
on a longer page. A page already containing the rotation statement
cannot be a proper prefix of the trusted header.
-/
namespace FormalProof4FHE.HasteBoots.HayateStatementContinuity

open NativeRootMessage (Digest)
open NativeTranscript (utf8)
open HayateProfileHeader (header)
open HayateHistory (Page read)
open HayatePayload (parent fields message atSlot)
open HayateParentBytes (name direct Primary Secondary readMain readKey main_exact key_exact)
open HayateArchive (Book cache calls ids)
open HayateByteDomain (left)
open HayateBookOrder (Ordered pages retained)
open HayateLocations (Version)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

variable {prof : Protocol16BlowupProfile} {d : Digest} {v : Version} {k : ℕ} {small : k ≤ 1024}
    {z p : Page} {x a : Primary v k} {y b : Secondary v k}

theorem absent (prof : Protocol16BlowupProfile) (d : Digest) (v : Version) (k : ℕ) :
    atSlot (header prof d) (name v k) 0 = none := by
  have diff : utf8 "typed prime field" ≠ utf8 (name v k) ∧
      utf8 "classical challenge schedule" ≠ utf8 (name v k) ∧
      utf8 HayateProfileBytes.profileLabel ≠ utf8 (name v k) := by
    unfold name
    split
    · decide +kernel
    split <;> decide +kernel
  simp only [header,HayateParent.header,HayateProfileHeader.phase,atSlot,fields,message,
    List.cons_append,List.nil_append,List.filterMap_cons,List.filterMap_nil,
    show (0 : Fin 9) ≠ 1 by decide,false_and,true_and,diff.1,diff.2.1,diff.2.2,ite_false]
  rfl

def Related (z p : Page) := parent z <+: parent p ∨ parent p <+: parent z

theorem same (le : Related z p) (hd : header prof d <+: parent p)
    (one : readMain v k small (parent z) = some a)
    (two : readMain v k small (parent p) = some x) :
    header prof d <+: parent z ∧ a = x := by
  have hx := (main_exact ..).mp one
  have hy := (main_exact ..).mp two
  rcases le with h|h
  · refine ⟨?_,HayateParentBytes.main_once _ _ _ _ _ _ (retained h hx) hy⟩
    rcases List.prefix_or_prefix_of_prefix hd h with yes|no
    · exact yes
    obtain ⟨tail,eq⟩ := no
    have found : atSlot (header prof d) (name v k) 0 =
        some ((HayateParentBytes.rotation v k small).encode a) := by
      rw [← eq]
      unfold atSlot fields
      rw [List.filterMap_append,List.getElem?_append_left]
      · exact hx
      exact (List.getElem?_eq_some_iff.mp hx).choose
    rw [absent] at found
    contradiction
  exact ⟨hd.trans h,HayateParentBytes.main_once _ _ _ _ _ _ hx (retained h hy)⟩

theorem secondary (le : Related z p)
    (one : readKey v k small (parent z) = some b)
    (two : readKey v k small (parent p) = some y) : b = y := by
  have hx := (key_exact ..).mp one
  have hy := (key_exact ..).mp two
  rcases le with h|h
  · exact HayateParentBytes.key_once _ _ _ _ _ _ (retained h hx) hy
  exact HayateParentBytes.key_once _ _ _ _ _ _ hx (retained h hy)

variable {m off : ℕ} {book : Book m} {domain : 34 ≤ m} {plan : List Bool}

def At (book : Book m) (domain : 34 ≤ m) (off : ℕ) (plan : List Bool)
    (i : Fin plan.length) (z : Page) :=
  (read (left m (ids book domain off plan i))).read (cache book) = some z

theorem relative (order : Ordered book) (fits : off+plan.length ≤ (calls book).length)
    {i j : Fin plan.length} (hi : At book domain off plan i z) (hj : At book domain off plan j p) :
    Related z p := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact .inl (pages order (by omega) (by omega) hi hj)
  · unfold At at hi hj
    obtain rfl := Option.some.inj (hi.symm.trans hj)
    exact .inl (List.prefix_refl _)
  exact .inr (pages order (by omega) (by omega) hj hi)

end
end FormalProof4FHE.HasteBoots.HayateStatementContinuity

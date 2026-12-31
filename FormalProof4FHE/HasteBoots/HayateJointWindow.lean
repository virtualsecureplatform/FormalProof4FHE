module
public import FormalProof4FHE.HasteBoots.HayateJointScope

@[expose] public section
/-! Recover all seed references by following at most 64 predecessor
links. The combined scope also retains the ordinary recursive openings.
Its size is bounded independently of the number of oracle queries. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire HayateDesign
open NativeRootMessage (Digest)
open WhirMultiProof (Cache)
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

variable (parse : Parse)

def links (parse : Parse) : (n : ℕ) → Digest → Scope (n * (2^32+2))
  | 0,_ => Scope.fixed ∅ (by simp)
  | n+1,d => (Scope.follow d fun x =>
      (links parse n (predecessor x).1).join (supplement parse (predecessor x).2)).widen
        (by rw [Nat.succ_mul]; omega)

def watched (parse : Parse) (b : Registry) (s : Finset Digest) (xs : List Frame) :=
  ∀ x ∈ xs, (supplement parse x).keys b.cache ⊆ s

def slice (d : Digest) := (Wire.window 256 d).join (links parse 64 d)

def probe (d : Digest) : HayateDatabase.Probe Cache (2^40) :=
  (slice parse d).probe.weaken (by decide +kernel)

variable {parse} {b : Registry} {s : Finset Digest} {role : Bool} {xs : List Frame}

theorem watched.capture (h : b.Recorded role xs) {n : ℕ} (cap : xs.length ≤ n) :
    watched parse b ((links parse n (b.run role xs)).keys b.cache) xs := by
  induction h generalizing n with
  | start => exact fun _ hx => by simp at hx
  | @next xs old x last ih =>
    cases n with
    | zero => simp at cap
    | succ n =>
      have prev := ih (n := n) (by simpa using cap)
      have inc : (links parse n (b.run role xs)).keys b.cache ∪ (supplement parse x).keys b.cache ⊆
          (links parse (n+1) (b.run role (xs ++ [x]))).keys b.cache := by
        have h := Scope.next _ (fun z =>
          (links parse n (predecessor z).1).join (supplement parse (predecessor z).2)) b.unique last
        rw [predecessor_link] at h
        rw [Registry.run_next,links]
        exact h
      intro y hy u hu
      rcases List.mem_append.mp hy with mem|mem
      · exact inc (mem_union.mpr (.inl (prev y mem hu)))
      · obtain rfl := List.mem_singleton.mp mem
        exact inc (mem_union.mpr (.inr hu))

structure Kept (parse : Parse) (b : Registry) (s : Finset Digest)
    (role : Bool) (xs : List Frame) : Prop where
  recs : b.kept s role xs
  seeds : watched parse b s xs

theorem Kept.before {l : List Frame} (h : Kept parse b s role xs) (pre : l <+: xs) :
    Kept parse b s role l :=
  ⟨Registry.kept_prefix h.recs pre,fun x hx => h.seeds x (pre.mem hx)⟩

theorem capture (parse : Parse) (h : b.Recorded role xs) (cap : xs.length ≤ 64) :
    Kept parse b ((slice parse (b.run role xs)).keys b.cache) role xs := by
  have a := Registry.capture h (cap.trans (show 64 ≤ 256 by decide))
  have c := watched.capture (parse := parse) h cap
  exact ⟨⟨fun l p => mem_union.mpr (.inl (a.1 l p)),
      fun x hx _ hd => mem_union.mpr (.inl (a.2 x hx hd))⟩,
    fun x hx _ hd => mem_union.mpr (.inr (c x hx hd))⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

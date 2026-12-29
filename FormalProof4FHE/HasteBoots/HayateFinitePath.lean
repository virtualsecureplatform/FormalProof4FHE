module
public import FormalProof4FHE.HasteBoots.HayateCalls

@[expose] public section
/-!
# Finite reads on an accepting path

Each transition that used a stream can be justified by the
finite prefix that it read on this execution. Local work needs
no such witness. There is no uniform upper bound on read length.
-/
namespace FormalProof4FHE.HasteBoots.HayateFinitePath

open InputIndexedOracle (World shake block)
open HayateWire (Bounded contents)
open HayateByteDomain (D X bytes union)
open HayateClean (Work)
open HayateXofReader (Verifier Stream run)
open HayateCalls (track actual)
open HayateFiniteRead (takeBytes Finishes)
open HayateFull (Integrity probability)
open HayateCircuit (Claim)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

variable {m n k : ℕ} {S B Z C : Type} (v : Verifier n S) (w : World) (s : S) (j : ℕ)

def Local (i : ℕ) (z : S) :=
  ∀ x, v.ask i z = some x → ∃ l, ∀ a : Stream, (∀ t < l, a t = shake w (contents x) t) →
    v.advance i z (some a) = v.advance i z (some (shake w (contents x)))

def Finite := ∀ i < j, Local v w i (run v w s i)

theorem same {y : World} {l : ℕ} (eq : takeBytes n l y = takeBytes n l w)
    (x : Bounded n) (i : ℕ) (hi : i < l) :
    shake y (contents x) i = shake w (contents x) i := by
  have e := congrFun (congrFun eq ((union n).symm x)) ⟨i,hi⟩
  change block y (contents ((union n) ((union n).symm x))) 0 l ⟨i,hi⟩ =
    block w (contents ((union n) ((union n).symm x))) 0 l ⟨i,hi⟩ at e
  simpa [block] using e

theorem stable (h : Finite v w s j) :
    ∃ l, ∀ y k, l ≤ k → takeBytes n k y = takeBytes n k w → run v y s j = run v w s j := by
  induction j with
  | zero => exact ⟨0,fun _ _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨l,b⟩ := ih (fun a ha => h a (by omega))
    cases e : v.ask i (run v w s i) with
    | none =>
      refine ⟨l,?_⟩
      intro y k g eq
      rw [run,run,b y k g eq,e]; rfl
    | some x =>
      obtain ⟨r,c⟩ := h i (by omega) x e
      refine ⟨max l r,?_⟩
      intro y k g eq
      rw [run,run,b y k (by omega) eq,e]
      exact c (shake y (contents x)) (fun t ht => same w eq x t (by omega))

variable (init : Z → S) (verify : S → Prop)

def Reads := ∀ w z, verify (run v w (init z) j) → Finite v w (init z) j

theorem finishes (claim : S → C) (read : Reads v j init verify) :
    Finishes v j init verify claim := by
  intro y z
  dsimp only
  intro h
  obtain ⟨l,a⟩ := stable v y (init z) j (read y z h)
  exact ⟨l,fun u e => by rw [a u l le_rfl e]; exact ⟨h,rfl⟩⟩

theorem recorded (claim : S → C) (h : Finishes v j init verify claim) :
    Finishes (track v) j (fun z => (init z,[])) (fun z => verify z.1) (fun z => claim z.1) := by
  intro y z
  simp only [actual]
  exact h y z

variable [Fintype B] [DecidableEq B] (p : HayateLong.Circuit n k B) (q : ℕ)
    (start : Work (D n) (X n) B → S)

theorem probability_eq (claim : S → C) (bad : C → Prop) :
    probability (track v) j p q (fun z => (start z,[])) (fun z => verify z.1)
      (fun z => claim z.1) bad = probability v j p q start verify claim bad := by
  unfold probability HayateFull.loss
  simp only [actual]

theorem remove (claim : S → Claim m)
    (secure : Integrity (track v) j p q (fun z => (start z,[])) (fun z => verify z.1)
      (fun z => claim z.1)) : Integrity v j p q start verify claim := by
  unfold Integrity at secure
  rw [probability_eq,probability_eq] at secure
  exact secure

end
end FormalProof4FHE.HasteBoots.HayateFinitePath

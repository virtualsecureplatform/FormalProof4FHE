module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeBanks

@[expose] public section
/-! Instantiate both banks with range tables and bounded, arbitrary source values. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeInstance
open WhirHonestNativeBanks (left right range)
open WhirHonestNativeLookup (keys brSizes ksSizes)
open WhirHonestNativeProjection (Projection branch data stage)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context build)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (Req)
open WhirJointSource (Values Pointer)
open WhirHonestNativeAllocation (equations gates)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open WhirOtp (Memory)
noncomputable section

abbrev Rows (r : ℕ) := Fin r → ℕ → Fin 31

def values {r : ℕ} (v : Rows r) : Values r := fun i j => (v i j).val

theorem contains {sizes : List ℕ} (pos : ∀ i, 31 ≤ sizes.get i)
    (i : Req (keys (range sizes))) (a : Fin 31) :
    [(a.val : Goldilocks)] ∈ ((keys (range sizes)).get i).table := by
  obtain ⟨j,eq⟩ := List.mem_ofFn.mp (List.get_mem (keys (range sizes)) i)
  rw [← eq]
  apply List.mem_ofFn.mpr
  exact ⟨⟨a.val,a.isLt.trans_le (pos j)⟩,rfl⟩

theorem member {s : Setup} {r : ℕ} (p : Projection s r)
    (c : WhirGkrLayout.Chain s equations gates) (v : Rows r)
    (h : ∀ i (a : Fin 31), [(a.val : Goldilocks)] ∈ (s.keys.get i).table) :
    WhirHonestRegisteredPlan.Member (branch p c (values v)) (values v) := by
  intro i u _
  have get (j : Pointer r 18) :
      ∃ a : Fin 31, WhirHonestPointers.get (values v) j = (a.val : Goldilocks) := by
    rcases j with _|⟨i,j⟩
    · exact ⟨0,by simp [WhirHonestPointers.get]⟩
    · exact ⟨v i j.val,rfl⟩
  let ptr := WhirHonestRegisteredPlan.layout (branch p c (values v)) (p.roots (p.col i)) u
  obtain ⟨a,ha⟩ := get ptr
  change (List.ofFn fun _ : Fin 1 => WhirHonestPointers.get (values v) ptr) ∈ _
  rw [List.ofFn_succ,List.ofFn_zero,ha]
  exact h i a

structure Inputs where
  rootsL : Fin 18 → Digest
  rootsR : Fin 25 → Digest
  br : Rows 186
  ks : Rows 25
  memory : Memory
  first : Memory
  second : Memory

def recipe (c : Context) (u : Inputs) : WhirHonestNativeSeed.Recipe :=
  let p := left (range brSizes) u.rootsL
  let q := right (range ksSizes) u.rootsR
  let x := data p
  let y := data q
  let l := stage p (plan x y).left (values u.br)
    (member p _ u.br (contains (sizes := brSizes) (by decide)))
  let r := stage q (plan x y).right (values u.ks)
    (member q _ u.ks (contains (sizes := ksSizes) (by decide)))
  build c x y l r u.memory u.first u.second

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeInstance

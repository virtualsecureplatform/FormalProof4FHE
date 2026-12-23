import FormalProof4FHE.LWE.GSWOneCircularReorderHardness

/-! # The Boolean input signals retain every stored coefficient -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open GSWSampling GSWStoredSecurityView GSWMixedStoredView GSWPublicKey GSWAccumulator

variable {q n m p w : ℕ}

theorem word_ext (hq : q = 2^w) {x y : ZMod q}
    (h : ∀ i : Fin w, (word w x).getLsbD i.val = (word w y).getLsbD i.val) : x = y := by
  subst q
  have he : word w x = word w y := by
    apply BitVec.eq_of_getLsbD_eq
    exact fun i hi ↦ h ⟨i,hi⟩
  apply ZMod.val_injective
  simpa [word,Nat.mod_eq_of_lt x.val_lt,Nat.mod_eq_of_lt y.val_lt] using congrArg BitVec.toNat he

theorem batch_ext (hq : q = 2^w) {x y : BatchTranscript (ZMod q) n m}
    (h : ∀ f ∈ batch q n m w, f x = f y) : x = y := by
  apply Prod.ext
  · ext i j
    exact word_ext hq fun u ↦ h _ ⟨(some i,j,u),rfl⟩
  · funext j
    exact word_ext hq fun u ↦ h _ ⟨(none,j,u),rfl⟩

theorem vectors {α : Type} {v u : Vector α n} (h : ∀ i, v.get i = u.get i) : v = u := by
  apply Vector.ext
  exact fun i hi ↦ h ⟨i,hi⟩

variable (g : GSWGadget.Parameters q)

theorem roundtrip (v : StoredView g n p) :
    storeTranscript g (readView g (maskingView g v)) = v := by
  apply Prod.ext
  · apply vectors
    intro i
    apply vectors
    intro j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;>
      simp [storeTranscript,readView,maskingView,GSWMasking.tableOfPublicKey,
        publicColumn,GSWOperations.ciphertextMatrix,storePublicKey,publicKeyView,Vector.get] <;> rfl
  · apply vectors
    intro t
    apply vectors
    intro i
    apply vectors
    intro j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;>
      simp [-finProdFinEquiv_symm_apply,storeTranscript,readView,maskingView,
        controlColumn,GSWOperations.ciphertextMatrix,storeCiphertext,ciphertextView,Vector.get] <;> rfl

theorem stored_ext (hq : q = 2^w) {x y : StoredView g n p}
    (h : ∀ f ∈ stored g p n w, f x = f y) : x = y := by
  have he : readView g (maskingView g x) = readView g (maskingView g y) :=
    batch_ext hq fun f hf ↦ h _ ⟨f,hf,rfl⟩
  exact (roundtrip g x).symm.trans ((congrArg (storeTranscript g) he).trans (roundtrip g y))

def encoding (n p : ℕ) :
    StoredView g n p ≃ BatchTranscript (ZMod q) n (errorCount g n p) :=
  ⟨fun v ↦ readView g (maskingView g v),storeTranscript g,roundtrip g,readView_storeTranscript g⟩

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

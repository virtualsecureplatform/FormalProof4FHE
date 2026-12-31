module
public import FormalProof4FHE.HasteBoots.HayateJointSlots
public import FormalProof4FHE.HasteBoots.HayateJointQuantum
public import FormalProof4FHE.HasteBoots.HayateSwitchTranscript

@[expose] public section
/-! Exact BatchFold chain frames for the projected code. Slot zero of
the replay metadata holds the 64-byte child challenge. Resolving that
digest in the recorded cache fixes the layout, hence the complete word.
The layout decoder is fixed before the challenge table is sampled. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire HayateDesign PublicCoin
open NativeTranscript (utf8)
open NativeRootMessage (Digest)
open TranscriptFrame (littleEndian fromLittleEndian fromLittleEndian_littleEndian)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

abbrev Parse := Bytes → Option (Σ n, Layout n)

def registered (parse : Parse) (b : Registry) (seed : Digest) {n : ℕ} (l : Layout n) :=
  ∃ key, b.cache key = some seed ∧ parse key = some ⟨n,l⟩

theorem registered.unique {parse : Parse} {b : Registry} {seed : Digest} {n : ℕ}
    {l u : Layout n} (h : registered parse b seed l) (k : registered parse b seed u) : l = u := by
  obtain ⟨x,hx,px⟩ := h
  obtain ⟨y,hy,py⟩ := k
  have eq : x = y := Classical.byContradiction fun ne => b.unique ⟨x,y,seed,ne,hx,hy⟩
  subst y
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj (px.symm.trans py))).2

def header {i : Fin 6} {n : ℕ} (seed : Digest) (x : Point i) (v : Scales n Ext) : List Frame :=
  [⟨128,utf8 "hayate/prs/batchfold/v1"⟩,⟨129,List.ofFn seed⟩,
    fieldFrame 1 (List.ofFn x),fieldFrame 2 (List.ofFn v)]

theorem header_eq {i : Fin 6} {n m : ℕ} {s u : Digest} {x y : Point i}
    {v : Scales n Ext} {r : Scales m Ext}
    (eq : header (i := i) s x v = header (i := i) u y r) :
    s = u ∧ x = y ∧ List.ofFn v = List.ofFn r := by
  obtain ⟨seed,rest⟩ := List.cons.inj (List.cons.inj eq).2
  obtain ⟨points,targets⟩ := List.cons.inj rest
  exact ⟨List.ofFn_injective (congrArg Frame.data seed),
    List.ofFn_injective (fieldFrame_inj _ points),fieldFrame_inj _ (List.singleton_inj.mp targets)⟩

def headerCode (parse : Parse) (b : Registry) (i : Fin 6) (bound : ℕ) :
    Wire.Encoding Metadata (Selected i bound) where
  put m u := header (i := i) (m.roots 0) u.2.2.1 u.2.2.2
  ok m u := ∃ l : Layout (u.1.val+1), registered parse b (m.roots 0) l ∧
    u.2.1 = l.source i b.cache
  len _ _ _ _ := rfl
  quiet _ _ := rfl
  inject := by
    rintro m ⟨j,c⟩ k ⟨p,d⟩ ⟨l,hl,hc⟩ ⟨u,hu,hd⟩ eq
    obtain ⟨seed,points,targets⟩ := header_eq (i := i) eq
    have same : j = p := by
      have len := congrArg List.length targets
      simp only [List.length_ofFn, Nat.add_right_cancel_iff] at len
      exact Fin.ext len
    subst p
    rw [← seed] at hu
    have shape := hl.unique hu
    subst u
    have columns : c.1 = d.1 := hc.trans hd.symm
    have v : c.2.2 = d.2.2 := List.ofFn_injective targets
    exact congrArg (Sigma.mk j) (Prod.ext columns (Prod.ext points v))

def flat {t n : ℕ} (r : Fin t → Scales n Ext) :=
  List.ofFn fun i : Fin (t*n) => r (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem flat_at {t n : ℕ} (r : Fin t → Scales n Ext) (u : Fin t) (j : Fin n) :
    (flat r)[u.val*n+j.val]'(by simpa [flat,finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
      using (finProdFinEquiv (u,j)).isLt) = r u j := by
  have eq : u.val*n+j.val = (finProdFinEquiv (u,j)).val := by
    simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  simp only [flat,eq,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

theorem flat_inj {t n : ℕ} : Function.Injective (flat (t := t) (n := n)) := by
  intro r v h
  funext u j
  simpa using congrFun (List.ofFn_injective h) (finProdFinEquiv (u,j))

theorem one_draw {bound : ℕ} (j : Fin bound) (h : bound ≤ 1024) :
    calls [request 7 (j.val+1)] = 1 := by
  have ne : littleEndian 8 (j.val+1) ≠ littleEndian 8 0 := by
    intro eq
    have e := congrArg fromLittleEndian eq
    rw [fromLittleEndian_littleEndian _ _ (by omega),
      fromLittleEndian_littleEndian _ _ (by decide)] at e
    omega
  simp [calls,Frame.calls,request,ne]

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

module
public import FormalProof4FHE.HasteBoots.HayateSwitchRetained

@[expose] public section
/-! Preservation of base and extension words, commitment metadata and
statement fields through the database projection for all six stages. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
namespace Registry

variable {b : Registry} {role : Bool} {s : Finset Digest} {xs ys : List Frame}
open HayateDesign HayateGoldSix NativeFields

def Fits (p : Plan K) := p.n = 2 ^ p.n.log2 ∧ p.n.log2 ≤ 20

theorem fit (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) :
    Fits (plan g a i) := by
  change (stage i).N = 2 ^ (stage i).N.log2 ∧ (stage i).N.log2 ≤ 20
  exact (by decide +kernel : ∀ i, (stage i).N = 2 ^ (stage i).N.log2 ∧ (stage i).N.log2 ≤ 20) i

theorem keep_column {p : Plan K} (fits : Fits p) {r : Digest}
    (kept : (forest r).keys b.cache ⊆ s) (width : ℕ) (j : p.Col) :
    Backend.frozen width (b.cut s).cache r p.n.log2 j.val =
      Backend.frozen width b.cache r p.n.log2 j.val :=
  WhirCacheAgreement.word_same _ _ (subset_cache b.cache s)
    (forest_safe b.unique kept fits.2) j.val (j.isLt.trans_eq fits.1)

theorem keep_word {p : Plan K} (fits : Fits p) {r : Digest}
    (kept : (forest r).keys b.cache ⊆ s) :
    word (b.cut s) p r = word b p r := by
  funext j
  unfold word Backend.oracle
  rw [keep_column fits kept _ j]

theorem keep_base {p : Plan K} (fits : Fits p) {r : Digest}
    (kept : (forest r).keys b.cache ⊆ s) :
    base (b.cut s) p r = base b p r := by
  funext j row
  unfold base
  rw [keep_column fits kept _ j]


theorem child_preserved {prev : Metadata → List Frame} {p : Plan K} (fits : Fits p)
    (i : ℕ) : Preserved b s role prev (child b p i) (child (b.cut s) p i) 1 where
  cap _ _ := le_rfl
  same m y h keep := by
    have kept : (extra ⟨8,List.ofFn (m.roots i)⟩).keys b.cache ⊆ s :=
      keep.2 _ (List.mem_append.mpr (.inr List.mem_cons_self))
    exact ⟨h.trans (keep_word fits (has_tree kept)).symm,rfl⟩

theorem header_preserved (seeded : b.has (setupInput role (b.rest role)))
    (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) :
    Preserved b s role (fun _ => []) (headerCode b role g a i)
      (headerCode (b.cut s) role g a i) 3 where
  cap _ _ := le_rfl
  same m c h keep := by
    let q := statement b role m c
    have cap : q.weights.length ≤ 2^18 := by
      simp only [q,statement,List.length_map,List.length_ofFn]
      exact (by decide +kernel : ∀ i, (stage i).K ≤ 2^18) i
    change b.kept s role (q.frames b.hash) at keep
    have kept : (extra ⟨0,List.ofFn (m.roots 0)⟩).keys b.cache ⊆ s :=
      keep.2 _ List.mem_cons_self
    obtain ⟨frames,record⟩ := retain_statement q rfl cap h.2 keep
    have seed : (b.cut s).seed role = b.seed role := by
      exact (retains seeded (keep.1 [] List.nil_prefix)).1
    have eq : statement (b.cut s) role m c = q := by simp [statement,q,seed]
    change (_ ∧ logged (b.cut s) (statement (b.cut s) role m c)) ∧
      (statement (b.cut s) role m c).frames (b.cut s).hash = q.frames b.hash
    rw [eq]
    exact ⟨⟨h.1.trans (keep_base (fit g a i) (has_tree kept)).symm,record⟩,frames⟩

end Registry

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

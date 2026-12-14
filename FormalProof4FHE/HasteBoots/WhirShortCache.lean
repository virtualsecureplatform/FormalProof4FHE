module
import all Init.Data.String.Defs
public import FormalProof4FHE.HasteBoots.WhirMainRaw

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirShortCache
open InputIndexedOracle NativeTranscript ObservationReplay
open WhirSharedMachine (history view seen)
open WhirMerkleCache (cache reveal keys mem_keys)
open WhirMultiProof (Cache extWord ext node frozen resolve word)
open NativeRootMessage (Digest)
open WhirJointQueries (coord queryInput powInput)
open WhirFoldTransfer (Attempt fresh)
open scoped Classical
noncomputable section

/-- The largest extension leaf has a fixed 88-byte header and 16 quartics. -/
def Short (x : Input) := x.length ≠ 51 ∧ x.length ≤ 728

def restrict (old : Cache) : Cache := fun x => if Short x then old x else none

theorem resolve_same {P : Type} (old : Cache) (enc : P → Input) (fallback : P) (d : Digest)
    (h : ∀ p, Short (enc p)) :
    resolve (restrict old) enc fallback d = resolve old enc fallback d := by
  simp only [resolve,restrict,h,↓reduceIte]

theorem path (old : Cache) (root : Digest) (depth h i : ℕ) :
    frozen (restrict old) root depth h i = frozen old root depth h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    rw [frozen,frozen,ih,resolve_same]
    intro p
    simp [Short,WhirMultiProof.node_length]

theorem leaf (ctx : Digest) (round i : ℕ) {k : ℕ} (hk : k ≤ 4)
    (v : Fin (2^k) → WhirMultiProof.Quartic) : Short (ext ctx round i v) := by
  have tag : (utf8 "WHE1").length = 4 := by decide +kernel
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  simp only [Short,ext,WhirMultiProof.header,List.length_append,tag,List.length_ofFn,
    TranscriptFrame.littleEndian_length,WhirMultiProof.array_len _ WhirMultiProof.quartic_len]
  omega

theorem read (ctx : Digest) (round : ℕ) (old : Cache) (root : Digest) (b k : ℕ) (hk : k ≤ 4) :
    extWord ctx round (restrict old) root b k = extWord ctx round old root b k := by
  funext i j
  unfold extWord word
  rw [path,resolve_same _ _ _ _ (leaf ctx round i.val hk)]

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)

def shortKeys (log : List Observation) := (keys log).filter (fun x => decide (Short x))

def inspect (i : ℕ) (u : World) : Execution Cache :=
  let log := (history step i start u).2
  WriterT.mk (restrict (cache step start i u),log.map view ++ (shortKeys log).map (reveal u))

theorem replay (i : ℕ) : Replayable (inspect step start i) := by
  constructor
  · intro u
    refine (agrees_append _ _ _).mpr ⟨WhirMerkleCache.truthful_view step start i u,?_⟩
    intro o ho
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ho
    simp [Matches,reveal,bytes]
  · intro u v h
    simp only [inspect,WriterT.run_mk,agrees_append] at *
    have same := WhirMerkleCache.history_eq step start i u v h.1
    have eq (x) (hx : x ∈ shortKeys (history step i start u).2) :
        block v x 0 64 = block u x 0 64 :=
      WhirMerkleCache.reveal_eq u v x (h.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    rw [same]
    apply Prod.ext
    · funext x
      have hs : seen step x i start v = seen step x i start u := by unfold seen; rw [same]
      by_cases short : Short x
      · by_cases hit : seen step x i start u = true
        · have he := eq x (List.mem_filter.mpr ⟨(mem_keys _ _).mpr hit,decide_eq_true short⟩)
          simp [restrict,short,cache,hs,hit,he]
        · simp [restrict,short,cache,hs,hit]
      · simp [restrict,short]
    · simp only [List.append_cancel_left_eq]
      apply List.map_congr_left
      intro x hx
      simp only [reveal,bytes,eq x hx]

variable {b k : ℕ}

theorem free {i t : ℕ} {a : Attempt b k} {u : World}
    (long : 728 < (queryInput a.seed a.nonce t).length)
    (h : fresh t a (history step i start u).2) :
    ∀ j, WhirSharedShake.shift (coord (powInput a.seed a.nonce) (queryInput a.seed a.nonce t) t j) ∉
      footprint (inspect step start i u).run.2 := by
  intro j hj
  obtain ⟨o,ho,mem⟩ := Finset.mem_biUnion.mp hj
  rcases List.mem_append.mp (List.mem_toFinset.mp ho) with prior|added
  · exact h j (Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr prior,mem⟩)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp added
  obtain ⟨len,cap⟩ : Short x := of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨_,_,e⟩ := Finset.mem_image.mp mem
  cases j <;> simp only [WhirSharedShake.shift,coord] at e <;> split_ifs at e <;>
    simp only [Sum.inl.injEq,Prod.mk.injEq] at e
  · exact len (e.1 ▸ by assumption)
  · exact long.not_ge (e.1 ▸ cap)
  · exact long.not_ge (e.1 ▸ cap)

end
end FormalProof4FHE.HasteBoots.WhirShortCache

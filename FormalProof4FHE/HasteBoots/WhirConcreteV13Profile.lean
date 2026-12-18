module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeContext
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Key

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13Profile

open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirHonestDecoderPrefix (Descriptor)
open WhirConcreteV13Key (Key)
noncomputable section

/- Exported by vfhe/examples/export_whir_profile.rs. Keep the serialized
descriptor, role contexts and inner tree contexts distinct. -/
def bytes (xs : Input) (size : xs.length = 64) : Digest :=
  fun i => xs[i.val]'(size.symm ▸ i.isLt)

def descriptor : Descriptor :=
  ⟨5,by decide,[5, 19, 4, 106, 0, 0, 21, 4, 106, 0, 0, 9, 4, 106, 0, 0,
    11, 4, 106, 0, 0, 4, 0, 20, 49, 56, 52, 52, 54, 55, 52, 52,
    48, 54, 57, 52, 49, 52, 53, 56, 52, 51, 50, 49, 4, 64, 1, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0,
    0, 1, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 15, 115,
    104, 97, 107, 101, 50, 53, 54, 45, 53, 49, 50, 45, 118, 49, 53, 102,
    114, 97, 109, 101, 100, 45, 115, 104, 97, 107, 101, 50, 53, 54, 45, 99,
    97, 110, 111, 110, 105, 99, 97, 108, 45, 114, 101, 106, 101, 99, 116, 105,
    111, 110, 45, 97, 116, 111, 109, 105, 99, 45, 99, 111, 108, 117, 109, 110,
    115, 45, 118, 53, 18, 0],.shake⟩

def profile : Digest := bytes [141, 66, 4, 9, 150, 110, 175, 17, 185, 62, 34, 249, 27, 147, 76, 172,
    58, 55, 123, 240, 174, 9, 239, 39, 133, 124, 196, 35, 63, 199, 239, 99,
    80, 195, 152, 76, 57, 237, 155, 177, 87, 83, 108, 242, 85, 235, 81, 89,
    162, 65, 92, 2, 155, 54, 47, 72, 55, 225, 220, 100, 171, 237, 168, 230] (by decide)

def lift : Digest := bytes [192, 93, 77, 88, 17, 229, 27, 214, 78, 60, 176, 121, 205, 4, 27, 84,
    183, 232, 103, 191, 81, 84, 224, 58, 170, 125, 200, 45, 173, 126, 192, 84,
    179, 15, 132, 189, 61, 34, 68, 37, 163, 195, 119, 173, 228, 237, 56, 241,
    74, 50, 95, 62, 116, 190, 227, 60, 163, 22, 118, 223, 211, 5, 131, 16] (by decide)

def aux : Digest := bytes [56, 28, 227, 58, 140, 116, 119, 175, 179, 90, 177, 164, 170, 148, 24, 11,
    104, 27, 75, 184, 68, 254, 91, 50, 100, 93, 246, 169, 151, 149, 202, 47,
    136, 10, 27, 92, 229, 59, 213, 230, 186, 103, 128, 240, 95, 100, 102, 165,
    100, 202, 113, 127, 141, 0, 185, 45, 134, 250, 210, 241, 212, 121, 107, 37] (by decide)

def source : Digest := bytes [202, 202, 29, 163, 55, 9, 149, 83, 197, 91, 234, 237, 97, 159, 180, 169,
    94, 229, 193, 8, 91, 130, 251, 79, 179, 142, 138, 183, 170, 235, 112, 221,
    143, 24, 56, 78, 72, 211, 65, 240, 248, 108, 183, 240, 51, 180, 226, 164,
    94, 209, 142, 43, 53, 66, 82, 230, 17, 46, 27, 190, 140, 81, 80, 240] (by decide)

def helper : Digest := bytes [51, 222, 77, 133, 225, 75, 66, 121, 110, 243, 58, 136, 231, 238, 39, 156,
    66, 57, 78, 33, 106, 14, 17, 143, 69, 62, 19, 85, 85, 28, 196, 102,
    200, 82, 99, 68, 149, 109, 192, 79, 185, 145, 50, 164, 190, 145, 22, 161,
    72, 19, 82, 48, 65, 62, 65, 189, 101, 117, 2, 41, 251, 191, 26, 201] (by decide)

def finalSource : Digest := bytes [162, 237, 128, 242, 174, 210, 104, 11, 231, 73, 180, 33, 171, 136, 142, 209,
    71, 19, 115, 17, 218, 72, 217, 110, 166, 122, 15, 222, 0, 164, 24, 160,
    196, 10, 56, 153, 119, 75, 240, 162, 119, 94, 99, 99, 202, 28, 253, 33,
    108, 73, 31, 2, 105, 155, 98, 2, 145, 171, 125, 37, 184, 32, 95, 176] (by decide)

def plain : Digest := bytes [224, 94, 247, 143, 165, 135, 185, 247, 191, 107, 228, 187, 184, 190, 187, 69,
    82, 63, 92, 230, 85, 182, 205, 186, 156, 28, 96, 222, 223, 235, 230, 221,
    157, 218, 79, 168, 28, 118, 77, 50, 230, 126, 219, 144, 132, 134, 228, 90,
    84, 159, 150, 36, 122, 208, 17, 87, 104, 224, 181, 80, 182, 170, 252, 219] (by decide)

def finalHelper : Digest := bytes [186, 154, 52, 229, 3, 132, 193, 215, 106, 165, 78, 50, 74, 249, 137, 50,
    83, 175, 205, 213, 39, 195, 196, 213, 163, 157, 236, 80, 225, 155, 141, 243,
    27, 28, 160, 188, 210, 25, 255, 90, 162, 108, 11, 226, 21, 119, 123, 104,
    249, 104, 137, 147, 44, 140, 31, 141, 135, 194, 85, 83, 232, 38, 112, 215] (by decide)

def contexts (i : Fin 17) : Digest :=
  if i.val = 5 then helper else if i.val = 16 then finalHelper
  else if i.val < 11 then source else finalSource

set_option maxRecDepth 4096 in
def template (pk : Key) : Trusted :=
  ⟨pk,0,0,source,finalSource,contexts,descriptor,by decide⟩

def config := WhirHonestNativeContext.initial profile aux lift plain true 0

theorem geometry :
    config.pow18 = true ∧ config.budget = 2^42 ∧
    config.profile = profile ∧ config.lc = lift ∧ config.rc = plain ∧
    config.aux = aux ∧ descriptor.version = 5 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13Profile

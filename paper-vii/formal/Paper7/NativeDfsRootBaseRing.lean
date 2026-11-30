import Paper7.NativeDfsRootDirectFile
import Paper7.AlgebraFrozenOrder
/-! The direct ordinary root returns the original truncated polynomial
ring, including all high V coefficients. The embedding of a scalar word
into the extra U basis is a ring homomorphism, so projecting the U-zero
coordinate after contraction recovers the original complete answer. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.RootWord
open FinitePrecision MainReconstruction Polynomial PermissionJetRingRegisters NativeFinite
open scoped Polynomial

def base (f:TruncatedProbeMenu.Base[X]) (w:ℕ):Word w→+*NativeWords.Word (AdjoinRoot f) w:=
  TruncatedProbeMenu.residueCast (NativeWords.two_zero (AdjoinRoot f) w)
def input (w ell:ℕ) (xs:ℕ→Word w):Jet (Word w) ell:=
  takeJet ell (JetEntrances.representative (fun i:Fin ell=>xs i.val))
def embedding (f:TruncatedProbeMenu.Base[X]) (w ell:ℕ):Jet (Word w) ell→+*AlgebraWord f w ell:=
  NativeOrder.jetMap (base f w) ell

theorem base_value (f:TruncatedProbeMenu.Base[X]) (w:ℕ) (x:Word w):base f w x=(x.val:NativeWords.Word (AdjoinRoot f) w):=by
  conv_lhs=>rw [←ZMod.natCast_zmod_val x]
  exact map_natCast _ _

theorem input_lift (f:TruncatedProbeMenu.Base[X]) (w ell:ℕ) (xs:ℕ→Word w):
    embedding f w ell (input w ell xs)=lift f w ell xs:=by
  rw [embedding,input,takeJet,NativeOrder.jetMap_mk,lift,takeJet]
  apply congrArg (AdjoinRoot.mk _)
  simp only [JetEntrances.representative,Polynomial.map_sum,Polynomial.map_monomial,base_value]

theorem read_base (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w ell:ℕ) (x:Jet (Word w) ell) (i:Fin ell):
    array f hm deg (embedding f w ell x) i 0=readJet ell i x:=by
  let z:Fin (n+1):=⟨0,Nat.zero_lt_succ _⟩
  rw [show (0:ℕ)=z.val from rfl,component f hm deg _ i z]
  have h:readJet ell i (embedding f w ell x)=base f w (readJet ell i x):=NativeOrder.jet_coord_map (base f w) ell i x
  rw [h,base_value,scalar,if_pos (show z.val=0 from rfl),ZMod.natCast_zmod_val]
end Paper7.NativeDfsLeaf.RootWord

namespace Paper7.NativeDfsActive.Direct
open NativeDfsLeaf NativeDfsLagrange.Original PermissionCoordinateInput PermissionJetRingRegisters
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.RingFiles MainReconstruction
open scoped BigOperators

def Problem.originalEntry (h:Problem) (i:Fin (h.g.V+h.g.H)) (bits:Word):=RootWord.input h.g.p h.g.ell (h.entry i bits)
def Problem.original (h:Problem):=NativeNetwork.contraction (fromPorts h.g.x h.g.y
  (fun v=>h.originalEntry (Fin.castAdd h.g.H v)) (fun v=>h.originalEntry (Fin.natAdd h.g.V v)))

theorem map_network {R S:Type} [CommRing R] [CommRing S] (φ:R→+*S) (x:Fin E→Fin V) (y:Fin E→Fin H)
    (l:Fin V→Word→R) (r:Fin H→Word→R):
    φ (NativeNetwork.contraction (fromPorts x y l r))=NativeNetwork.contraction (fromPorts x y (fun v bits=>φ (l v bits)) (fun v bits=>φ (r v bits))):=by
  unfold NativeNetwork.contraction
  simp only [map_sum,map_mul,map_prod]
  rfl

theorem Problem.original_claim (h:Problem):RootWord.embedding (PermissionModulusLift.lifted h.g.s) h.g.p h.g.ell h.original=h.claim:=by
  unfold Problem.original
  rw [map_network]
  simp only [Problem.originalEntry,RootWord.input_lift]
  rfl

theorem Problem.original_answer (h:Problem):
    h.answer=words h.g.p h.g.ell (fun j=>AlgebraCapacity.quotientCoeff (Polynomial.monic_X_pow h.g.ell) j h.original):=by
  unfold Problem.answer words
  apply List.flatMap_congr
  intro j hj
  apply congrArg (NativeBinary.encode h.g.p)
  rw [Problem.arr,←h.original_claim]
  exact RootWord.read_base _ _ (real_degree h.g.s) _ _ _ ⟨j,List.mem_range.mp hj⟩

end Paper7.NativeDfsActive.Direct
#print axioms Paper7.NativeDfsActive.Direct.Problem.original_answer

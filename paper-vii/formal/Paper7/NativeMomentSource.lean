import Paper7.NativeMomentLoop
import Paper7.NativePublicJetLiteral
import Paper7.AlgebraPermissionCompanionTable

/-! The moment's whole input file consists of actual fixed-width
binary indices, original assignment bits and original monic coefficients. -/
namespace Paper7.NativeMoment
open NativeBinary NativeJetBinaryPower WordSimulation.MultiTape Interpreter Flat
  PermissionCoordinateInput PermissionCoordinateAlgebra PermissionJetRingRegisters
  PermissionJetProductCell FinitePrecision Polynomial
open scoped Polynomial

def blocks (N:ℕ) (xs:ℕ→List Bool):List Bool:=(List.range N).flatMap xs
theorem blocks_length (h N:ℕ) (xs:ℕ→List Bool) (hlen:∀i,(xs i).length=h):
    (blocks N xs).length=N*h:=PermissionCoordinateBlocks.blocks_length _ _ _ hlen

theorem blocks_field (h N a j:ℕ) (xs:ℕ→List Bool) (hlen:∀i,(xs i).length=h)
    (m:ℤ→Bool) (hj:j<N) (raw:view m a (blocks N xs).length=blocks N xs):
    view m (a+h*j) h=xs j:=by
  induction N generalizing j with
  | zero=>omega
  | succ N ih=>
    have split:blocks (N+1) xs=blocks N xs++xs N:=by
      simp only [blocks,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split] at raw
    obtain ⟨left_,right_⟩:=view_split m a _ _ raw
    by_cases hi:j<N
    · exact ih j hi left_
    · have equality:j=N:=by omega
      subst j
      simpa only [blocks_length h N xs hlen,hlen,Nat.mul_comm N h] using right_

def indexFile (h N:ℕ) (index:ℕ→ℕ):List Bool:=blocks N (fun i=>(BitStream.low h (index i) []).reverse)
def flagFile (N:ℕ) (bits:ℕ→Bool):List Bool:=List.ofFn (fun i:Fin N=>bits i.val)
def coefficientFile {n w:ℕ} (c:Fin (n+1)→Word w):List Bool:=words w (n+1) (at_ c)
def sourceFile {n w:ℕ} (h N:ℕ) (index:ℕ→ℕ) (bits:ℕ→Bool) (c:Fin (n+1)→Word w):List Bool:=
  indexFile h N index++(flagFile N bits++coefficientFile c)

theorem index_length (h N:ℕ) (index:ℕ→ℕ):(indexFile h N index).length=N*h:=by
  apply blocks_length
  intro i
  simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]

theorem raw {n w:ℕ} (h N:ℕ) (index:ℕ→ℕ) (bits:ℕ→Bool) (c:Fin (n+1)→Word w):
    let xs:=sourceFile h N index bits c;let m:=NativeBinary.memory xs
    xs.length=N*h+N+(n+1)*w ∧
    (∀j,j<N → number (fun i=>m (h*j+i:ℕ)) h=index j%2^h) ∧
    (∀j,j<N → m (N*h+j:ℕ)=bits j) ∧
    ∀j:Fin (n+1),view m (N*h+N+w*j.val) w=encode w (c j):=by
  let X:=indexFile h N index;let Y:=flagFile N bits;let C:=coefficientFile c
  let m:=NativeBinary.memory (sourceFile h N index bits c)
  have lx:X.length=N*h:=index_length h N index
  have ly:Y.length=N:=List.length_ofFn
  have lc:C.length=(n+1)*w:=bytes ..
  have full_:view m 0 (X++(Y++C)).length=X++(Y++C):=memory_view _
  obtain ⟨xraw,rest⟩:=view_split m 0 X (Y++C) full_
  obtain ⟨yraw,craw⟩:=view_split m (0+X.length) Y C rest
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · change (X++(Y++C)).length=_
    rw [List.length_append,List.length_append,lx,ly,lc]
    omega
  · intro j hj
    have word_:=blocks_field h N 0 j (fun i=>(BitStream.low h (index i) []).reverse)
      (fun i=>by simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]) m hj xraw
    rw [Nat.zero_add] at word_
    rw [NativePublicJet.number_view,word_,padded_value]
  · intro j hj
    rw [Nat.zero_add,lx,ly] at yraw
    have cell:=view_field m (N*h) N (fun i:Fin N=>bits i.val) yraw ⟨j,hj⟩
    exact cell
  · intro j
    have word_:=field w (n+1) (0+X.length+Y.length) j.val (at_ c) m j.isLt craw
    simpa only [Nat.zero_add,lx,ly,PermissionCoordinateAlgebra.index] using word_

#print axioms raw
end Paper7.NativeMoment

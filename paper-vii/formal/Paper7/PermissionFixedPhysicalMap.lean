import Paper7.PermissionFixedPairPayload
import Paper7.PermissionFixedShapePrinter

/-! Compose source-indexed ordinary transductions with their physical
input lengths. Pair projection retains the untouched public suffix. -/
namespace Paper7.PermissionFixedPhysicalMap
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized Counter ReductionLanguages
def Computed {I:Type*} (x y:I→Input):Prop:=∃M:Decider,∃o:Fin M.k,∃C e:ℕ,∀i,Decoder.At M o (x i) (y i) (C*((x i).1+1)^e)
theorem widen {M:Decider} {o:Fin M.k} {x y:Input} {u v:ℕ} (r:Decoder.At M o x y u) (h:u≤v):Decoder.At M o x y v:=by
  obtain ⟨t,ht,done⟩:=r;exact ⟨t,ht.trans h,done⟩
theorem compose {I:Type*} {x y z:I→Input} (f:Computed x y) (g:Computed y z):Computed x z:=by
  obtain ⟨M,a,C,e,first⟩:=f;obtain ⟨D,b,H,h,second⟩:=g
  let T:=fun n:ℕ=>C*(n+1)^e+1+H*(n+C*(n+1)^e+1)^h
  have poly:PolyBound T:=by unfold T;repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,d,cap⟩:=poly;refine ⟨call M a D,slot a b,K,d,?_⟩;intro i
  have size_:=Decoder.size (first i)
  have bnd:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right size_ 1) h)
  exact widen (Decoder.thenAt (first i) (second i)) ((Nat.add_le_add_left bnd _).trans (cap _))
theorem from_total {I:Type*} (x y:I→Input) (D:Decider) (o:Fin D.k) (f:Input→Input) (C e:ℕ)
    (total:PrintsWithin D o f (fun l=>C*(l+1)^e)) (value:∀i,f (x i)=y i):Computed x y:=by
  refine ⟨D,o,C,e,?_⟩;intro i;rw [←value];exact total _
theorem projection {I:Type*} (q y:I→Word):Computed (fun i=>Fields.word (Tagged.pairWord (q i) (y i))) (fun i=>Fields.word (q i)):=by
  refine ⟨Decoder.project,port 1,6,1,?_⟩;intro i;apply widen (Decoder.projected ..)
  simp [Fields.word,Tagged.pairWord,Fields.unary];omega
theorem pack {I:Type*} {x y:I→Input} (f:Computed x y):
    Computed x (fun i=>Fields.word (Tagged.pairWord (Fields.bits (y i)) (Fields.bits (x i)))):=by
  obtain ⟨M,o,C,e,run_⟩:=f
  let T:=fun n:ℕ=>3*n+5+1+C*(n+1)^e+1+(5*(n+C*(n+1)^e)+2*n+6)
  have poly:PolyBound T:=by unfold T;repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,d,cap⟩:=poly;refine ⟨PairMedia.pack M o,PairMedia.port M o,K,d,?_⟩;intro i
  have bound:=Decoder.size (run_ i)
  apply widen (Decoder.packed (run_ i));apply LE.le.trans _ (cap _)
  dsimp [T,PairMedia.fee];omega
theorem suffix {I:Type*} (a q y:I→Word):
    Computed (fun i=>Fields.word (Decoder.nested (a i) (q i) (y i))) (fun i=>Fields.word (a i++y i)):=by
  apply compose (y:=fun i=>Fields.word (Fields.unary (a i).length++(a i++y i)))
  · refine ⟨warm PermissionFixedPairPayload.flatten,port 10,12,1,?_⟩;intro i
    apply widen (PermissionFixedPairPayload.flattened ..);simp [Fields.word,Decoder.nested,Tagged.pairWord,Fields.unary];omega
  · refine ⟨warm PermissionFixedPairPayload.strip,port 0,8,1,?_⟩;intro i
    apply widen (PermissionFixedPairPayload.stripped ..);simp [Fields.word,Fields.unary];omega
theorem append_public {I:Type*} (q a y:I→Word) (r:Computed (fun i=>Fields.word (q i)) (fun i=>Fields.word (a i))):
    Computed (fun i=>Fields.word (Tagged.pairWord (q i) (y i))) (fun i=>Fields.word (a i++y i)):=by
  have keep:=pack (compose (projection q y) r)
  apply compose _ (suffix a q y)
  simpa only [Fields.bits_word,Decoder.nested] using keep
#print axioms append_public
end Paper7.PermissionFixedPhysicalMap


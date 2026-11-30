import Paper7.RegionSquareQueries
/-! One polynomial bounds every original record, prepared call, caller
frame and full D2 return at both levels of the square-root count. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open NativeDfsControl NativeDfsControl.Files CircuitBlocks.SparseCSP CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def rawLimit (d k b:ℕ):ℕ:=
  let m:=b+d*b+(d*k)*b+2
  2*b+b*((b+1)*(2*Block.sourceCap m+1))+1

theorem raw_length (h:Sparse s d k):s.source.length≤rawLimit d k s.b:=by
  let m:=s.b+d*s.b+(d*k)*s.b+2
  have row (i:Fin s.b): (s.block i).source.length≤2*Block.sourceCap m+1:=by
    have mass:(s.block i).mass≤m:=by
      have a:=h.clauses i;have b:=h.occurs i;unfold Block.mass m;omega
    apply (s.block i).source_size.trans
    dsimp only [Block.sourceCap];gcongr
  have bank:=directory_size (2*Block.sourceCap m+1) row
  rw [Instance.source,NativeDfsLeaf.Product.pair_size]
  simp only [tally,List.length_replicate]
  exact Nat.add_le_add_right (Nat.add_le_add_left bank _) _

structure Fits (s:Instance) (U:ℕ):Prop where
  raw:s.source.length≤U
  outer:s.outer.file.length≤U
  inner:∀y,(s.inner y).file.length≤U
  cell:∀(y:s.Shared) (i:Fin s.b),((s.inner y).request i.val).length+((s.block i).problem y).output.length≤U
  public_:∀j:Fin (2^publicWidth s.b),(s.outer.request j.val).length≤U
  width_:wordWidth s.b≤U
  blocks:s.b≤U

set_option maxHeartbeats 2400000 in
theorem measured (d k:ℕ):∃A e:ℕ,∀s:Instance,Sparse s d k→Fits s (A*(s.b+1)^e):=by
  let cap:=fun b:ℕ=>100*(rawLimit d k b+wordWidth b+b+1)
  have poly:PolyBound cap:=by
    let I:=PolyBound.identity;let c:=PolyBound.constant;let one:=c 1
    let mass:=((I.add ((c d).mul I)).add ((c (d*k)).mul I)).add (c 2)
    let recSize:=((c 70).mul ((mass.add one).pow 2)).add ((c 10).mul ((mass.add one).pow 3))
    let dat:=(((c 2).mul I).add (I.mul ((I.add one).mul (((c 2).mul recSize).add one)))).add one
    let wr:=(((c 16).mul (((I.add (c 2)).add (c 2)).pow 2)).add one).pow 2
    exact (c 100).mul (((dat.add (wr.add one)).add I).add one)
  obtain ⟨A,e,pay⟩:=poly;refine ⟨A,e,?_⟩;intro s h
  let r:=rawLimit d k s.b;let W:=wordWidth s.b;let U:=A*(s.b+1)^e
  have full:100*(r+W+s.b+1)≤U:=pay s.b
  have raw:s.source.length≤r:=raw_length h
  have public_:=public_count s.b;have t:=width_le s.b
  refine ⟨by omega,?_,?_,?_,?_,by change W≤U;omega,by omega⟩
  · change (pair (tally (2^publicWidth s.b)) (pair (tally W) s.source)).length≤U
    simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
  · intro y
    change (pair (tally s.b) (pair (tally W) (pair s.source (List.ofFn y)))).length≤U
    simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_ofFn];omega
  · intro y i
    have ans:((s.block i).problem y).output.length=W+1:=by
      change (NativeJetInteger.sign _::(BitStream.low W _ []).reverse).length=_
      simp [BitStream.low_length]
    rw [ans]
    change (pair (pair s.source (List.ofFn y)) (tally i.val)).length+(W+1)≤U
    simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_ofFn];have:=i.isLt;omega
  · intro j
    change (pair s.source (tally j.val)).length≤U
    simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];have:=j.isLt;omega

theorem word_room (b:ℕ):width b+1≤wordWidth b:=by
  have term:b+1≤NormalBarrier.Isolation.cap (b+2)+1:=by
    unfold NormalBarrier.Isolation.cap;nlinarith only [Nat.zero_le b,sq_nonneg (b:ℤ)]
  have product:=Nat.mul_le_mul term term
  have t:=width_le b
  change b*b+publicWidth b+1≤(NormalBarrier.Isolation.cap (b+2)+1)^2+1
  rw [pow_two];nlinarith only [product,t,Nat.zero_le b]

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.measured
#print axioms Paper7.RegionHierarchy.Square.word_room

import Paper7.CircuitBlocksD2RectRead
import Paper7.NativeGraphPrintedSymbols

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def rectangle (Q L n v:Term k):Plan k:=
  times Q (times L.up (times n.up.up (put (selectBit n.up.up.up v.up.up.up Q.up.up.up index.up.up index.up index))))

def squareWords (Q L n:ℕ) (c:ℕ→ℕ→ℕ):List Bool:=(List.range Q).flatMap (fun q=>NativeMoment.indexFile n L (c q))

theorem rectangular_payload (B n v:ℕ) (c:ℕ→ℕ→ℕ):
    squareWords (NativeD2ReplySource.count B) (NativeD2ReplySource.length B v) n c=NativeD2ReplySource.payload B n v c:=by
  let Q:=NativeD2ReplySource.count B;let L:=NativeD2ReplySource.length B v
  have pos:0<L:=by dsimp [L,NativeD2ReplySource.length];omega
  rw [squareWords,NativeD2ReplySource.payload,NativeMoment.indexFile,NativeGraphWriter.product_blocks]
  apply List.flatMap_congr;intro q _
  unfold NativeMoment.indexFile NativeMoment.blocks
  apply List.flatMap_congr;intro j member
  have low:j<L:=List.mem_range.mp member
  have div:(q*L+j)/L=q:=by rw [Nat.mul_comm q L,Nat.mul_add_div pos,Nat.div_eq_of_lt low,Nat.add_zero]
  have mod:(q*L+j)%L=j:=by simp [Nat.add_mod,Nat.mod_eq_of_lt low]
  unfold NativeD2ReplySource.flatten;change (BitStream.low n (c q j) []).reverse=(BitStream.low n (c ((q*L+j)/L) ((q*L+j)%L)) []).reverse
  rw [div,mod]

theorem rectangular_stream (Q L n v:Term k) (z:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ→ℕ→ℕ) (U:ℕ)
    (qs:Q.eval z≤U) (ws:n.eval z≤U) (ls:L.eval z≤U)
    (kept:agree ((countCells n v Q).eval z) m (memory (gathered (n.eval z) (v.eval z) c (Q.eval z))))
    (ranked:let W:=(recordSize n v Q).eval z;let A:=(countCells n v Q).eval z
      ∀q≤Q.eval z,∀u≤A,m (A+A+q*W*(A+1)+u:ℕ)=decide (before (n.eval z) (v.eval z) q=u)):
    text_ U m ((top (countCells n v Q)).eval z) (rectangle Q L n v) z=
      squareWords (Q.eval z) (L.eval z) (n.eval z) (cleaned (v.eval z) c):=by
  classical
  let cap:=(top (countCells n v Q)).eval z
  rw [rectangle,repeat_ _ _ _ _ _ _ qs,squareWords]
  apply List.flatMap_congr;intro q hq
  clear qs
  have qsmall:=List.mem_range.mp hq
  rw [repeat_ _ _ _ _ _ _ (by rw [Term.lifted];exact ls),Term.lifted,NativeMoment.indexFile,NativeMoment.blocks]
  apply List.flatMap_congr;intro j _
  rw [repeat_ _ _ _ _ _ _ (by simp only [Term.lifted];exact ws),Term.lifted,Term.lifted,low_digits,NativePublicBinary.reverse_ofFn]
  let N:=n.eval z;let x:=cleaned (v.eval z) c q j
  have reversed:List.ofFn (fun i:Fin N=>x.testBit i.rev.val)=List.ofFn (fun i:Fin N=>x.testBit (N-1-i.val)):=by
    apply congrArg List.ofFn;funext i;rw [Fin.val_rev];congr 1;omega
  rw [reversed,←flatten_range N (fun t=>x.testBit (N-1-t))]
  apply List.flatMap_congr;intro t ht
  let z':=extend (extend (extend z q) j) t
  have same (s:Term k):s.up.up.up.eval z'=s.eval z:=by simp only [z',Term.lifted]
  have qi:(index:Term (k+1)).up.up.eval z'=q:=by simp only [z',Term.lifted,index_value]
  have ji:(index:Term (k+2)).up.eval z'=j:=by simp only [z',Term.lifted,index_value]
  have ti:(index:Term (k+3)).eval z'=t:=index_value ..
  have cellEq:(countCells n.up.up.up v.up.up.up Q.up.up.up).eval z'=(countCells n v Q).eval z:=by
    simp only [countCells,Term.times_value,section_value,same]
  have widthEq:(recordSize n.up.up.up v.up.up.up Q.up.up.up).eval z'=(recordSize n v Q).eval z:=by simp only [section_value,same]
  have topEq:(top (countCells n.up.up.up v.up.up.up Q.up.up.up)).eval z'=cap:=by simp only [cap,top_,cellEq]
  have value:=selected n.up.up.up v.up.up.up Q.up.up.up index.up.up index.up index z' m c
    (by rw [qi,same];exact qsmall) (by rw [ti,same];exact List.mem_range.mp ht)
    (by simpa only [same,cellEq] using kept)
    (by simpa only [same,cellEq,widthEq] using ranked)
  rw [topEq,same,same,qi,ji,ti] at value
  rw [one_];apply congrArg List.singleton;exact determined _ _ value

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.rectangular_payload
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.rectangular_stream


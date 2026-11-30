import Paper7.PrecisionTransportSignedSize
import Paper7.NativeValueTotalFile

/-! Normalize one ordinary, framed signed program in chronological
order. The public block size is computed from the input file itself.
The fold carries its actual growing output media and measured pointer. -/
noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles.Signed
open NativeBoolean NativeDfsControl NativeDfsControl.Files NativeValueOracle NormalBarrier.QuotientRecovery
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
def acc (gs:List Gate) (j:ℕ):Files.Word:=Files.pair (tally (B_ gs)) (Files.pair (tally j) (Literals.spell (compile (B_ gs) 0 (gs.take j))))
theorem append_gate (B s:ℕ) (xs:List Gate) (g:Gate):compile B s (xs++[g])=compile B s xs++block B (s+xs.length) g:=by
  induction xs generalizing s with
  | nil=>simp [compile]
  | cons t xs ih=>
    rw [List.cons_append,compile,ih,compile,List.append_assoc,List.length_cons]
    rw [show s+(xs.length+1)=s+1+xs.length from by omega]
theorem advance:Computes (FoldFiles.ask gates_ acc) (FoldFiles.got gates_ acc):=by
  let src:=FoldFiles.ask gates_ acc;let T:=FoldFiles.Live gates_
  let g:=fun p:T=>p.1[p.2.val]'(by simpa only [gates_,List.length_map] using p.2.isLt)
  let q:=fun p:T=>(⟨B_ p.1,p.2.val,g p⟩:Query)
  let old:=fun p:T=>Literals.spell (compile (B_ p.1) 0 (p.1.take p.2.val))
  let c:=copy src
  have now:Prints src (fun p=>gateFile (g p)):=c.first.congr (fun p=>List.getElem_map gateFile)
  have qs:Prints src (input_∘q):=c.second.first.both (c.second.second.first.both now)
  have one:=qs.then_ (block_file.reindex q)
  have past:Prints src old:=c.second.second.second
  apply (c.second.first.both (c.second.second.first.successor.both (past.append one))).computes.congr
  intro p;have small:p.2.val<p.1.length:=by simpa only [gates_,List.length_map] using p.2.isLt
  change Files.pair _ (Files.pair _ (old p++Literals.spell (block _ _ (g p))))=acc p.1 (p.2.val+1)
  unfold acc old;rw [List.take_succ_eq_append_getElem small,append_gate,Literals.appends,List.length_take,Nat.min_eq_left small.le,Nat.zero_add]
theorem fold_size (gs:List Gate) (j:ℕ) (hj:j≤(gates_ gs).length):
    (acc gs j).length≤224*((FoldFiles.base gates_ acc gs).length+1)^4:=by
  let B:=B_ gs;let U:=(FoldFiles.base gates_ acc gs).length
  have b:B≤U:=by
    change (body gs).length≤(Files.pair (body gs) _).length
    rw [NativeDfsLeaf.Product.pair_size];omega
  have n:j≤B:=hj.trans (FoldFiles.length_ (gates_ gs))
  have bound:=prefix_bound gs j
  change (Literals.spell (compile B 0 (gs.take j))).length≤210*(B+1)^4 at bound
  have units:U+1≤(U+1)^4:=Nat.le_self_pow (by decide) _
  have exact_length:(Literals.spell (compile (B_ gs) 0 (gs.take j))).length≤210*(B+1)^4:=bound
  have pow_:(B+1)^4≤(U+1)^4:=Nat.pow_le_pow_left (Nat.add_le_add_right b _) _
  change (Files.pair (tally B) (Files.pair (tally j) _)).length≤224*(U+1)^4
  rw [NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.Product.pair_size,tally,tally,List.length_replicate,List.length_replicate]
  omega
theorem ordinary:Prints body (fun gs=>Literals.spell (compile (B_ gs) 0 gs)):=by
  let c:=copy body
  have boot:Prints body (FoldFiles.base gates_ acc):=c.both (c.length_.both (constant body (Files.pair [] [])))
  have run_:=FoldFiles.polynomial gates_ acc advance 224 4 fold_size
  have answer:=Capped.totalize (boot.computes.then_ run_)
  apply answer.second.second.congr;intro gs
  rw [gates_,List.length_map,List.take_length]
end Paper7.NativeValueOracle.IntegerFiles.Signed
#print axioms Paper7.NativeValueOracle.IntegerFiles.Signed.ordinary

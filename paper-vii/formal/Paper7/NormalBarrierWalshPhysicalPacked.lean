import Paper7.NormalBarrierWalshPhysicalWordPass

/-! A finite-control transducer starts with its two heads at the beginnings
of duplicate readable butterfly tracks and a blank third tape. It writes the
full ordered stage and halts. Total cost is at most four times the number
of encoded columns plus the final halt transition. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming

theorem count_le (xs:List Piece):xs.length≤(packed xs).length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change xs.length+1≤(block true x.content++packed xs).length
    rw [List.length_append,block_length]
    change xs.length+1≤(x.tail.length+1)+(packed xs).length;omega

theorem physical (xs:List Piece):
    let read_:=sym (none:Port) (packed xs)
    let bits:=(packed xs).length
    let last_:=config trans read_ read_ ⟨stop,bits,bits,result_ xs⟩
    ∃t≤4*bits+1,run printer (config trans read_ read_ (frame false true 0 0 [])) t=last_ ∧
      printer.table[code (read last_)]=none:=by
  let f:=sym (none:Port) (packed xs);let n:=(packed xs).length
  have fit:Fits f 0 (packed xs):=by intro i;simp [f,sym]
  have full:=all_pieces xs 0 0 [] f f fit fit
  change Runs trans f f (frame false true 0 0 []) (2*n+2*xs.length)
    (frame false true (0+n) (0+n) ([]++result_ xs)) at full
  simp only [zero_add,List.nil_append] at full
  have blank:f n=none:=by simp [n,f,sym]
  have terminal:Runs trans f f (frame false true n n (result_ xs)) 1 ⟨stop,n,n,result_ xs⟩:=by
    simpa [frame,next,trans,rule_,mode,blank,displacement] using single trans f f (frame false true n n (result_ xs))
  have num:2*n+2*xs.length+1≤4*n+1:=by have bound:=count_le xs;omega
  refine ⟨2*n+2*xs.length+1,num,?_,?_⟩
  · rw [printer,halt_run trans Phase.halted (by intro m a b h;simp [trans,rule_,h])]
    exact full.chain trans terminal
  · rw [printer,halt_table];rfl

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave.physical


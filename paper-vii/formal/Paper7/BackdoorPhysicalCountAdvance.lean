import Paper7.BackdoorPhysicalCountReply
import Paper7.BackdoorPhysicalCountRequest

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches.State
open Explicit Explicit.Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitBlocks.Boundary.Source
open NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat RankReduction.Physical.GateQueries

def submit (N R S:Term k):Family k:=.seq (advance N R S) (rankBook (.constant 0) (table N R S) N)
def ceiling (N R S:Term k):Term k:=endRank (table N R S) N

structure Updated (m:ℤ→Bool) (N R S:Term k) (v:Fin k→ℕ) (L:BackdoorCount.Input n r) (B:Support n) (j acc amount:ℕ):Prop where
  previous:Data m L B j acc
  total:view m ((newTotal N R S).eval v) (n+1)=BitStream.low (n+1) (acc+amount) []
  next:view m ((cursor N R S).eval v) (n+1)=BitStream.low (n+1) (j+1) []
  rank:RankBoard m ((table N R S).eval v) n (memAt B)

theorem updated (L:BackdoorCount.Input n r) (B:Support n) (j acc amount d:ℕ) (N R S:Term k) (v:Fin k→ℕ)
    (nv:N.eval v=n) (rv:R.eval v=r) (sv:S.eval v=(occurrences L).length) (small:d≤n+1) (fits:amount<2^d):
    Updated (rows 0 (memory (payload L B j acc++BitStream.low d amount [])) ((submit N R S).rows v)) N R S v L B j acc amount:=by
  let xs:=payload L B j acc;let ans:=BitStream.low d amount [];let m:=memory (xs++ans)
  let w:=n+1;let p:=xs.length;let z:=(scratch0 N R S).eval v
  let tot:=(newTotal N R S).eval v;let cur:=(cursor N R S).eval v;let t:=(table N R S).eval v
  have len:ans.length=d:=by simp [ans,BitStream.low_length]
  have src:Data m L B j acc:=read_ L B j acc ans
  have h:(wide N).eval v=w:=congrArg (·+1) nv
  have s_:(size N R S).eval v=p:=size_ L B j acc N R S v nv rv sv
  have sum_a:(sumAt N).eval v=n+w:=by change N.eval v+(wide N).eval v=_;rw [nv,h]
  have zp:z=p+w:=by change (size N R S).eval v+(wide N).eval v=_;rw [s_,h]
  have tp:tot=z+w:=congrArg (z+·) h
  have cp:cur=tot+w:=congrArg (tot+·) h
  have kp:t=cur+w:=congrArg (cur+·) h
  have len_x:p=n+w+w+(equations L).length:=by
    change (payload L B j acc).length=_;simp only [payload,List.length_append,Explicit.Original.allowed,List.length_ofFn,BitStream.low_length,List.length_nil,Nat.add_zero];dsimp only [w];omega
  have bfr:(xs++ans).length≤z:=by rw [List.length_append,len,zp];change p+d≤p+w;omega
  have ans_:=appended xs w d amount fits
  have add_:=added N R S v m j acc amount (by rw [nv,h];exact src.number) (by rw [sum_a,h];exact src.total)
    (by rw [s_,h];exact ans_) (by rw [h];exact blank_after (xs++ans) z w bfr)
  let m1:=rows 0 m ((advance N R S).rows v)
  have keep:agree tot m1 m:=add_.2.2
  have bmask:Line m1 0 n (memAt B):=src.mask.keep (by omega : 0+n≤tot) keep
  have bk:=rank_written (.constant 0) (table N R S) N v m1 (memAt B) (by simpa only [nv] using bmask) (by change 0+N.eval v≤t;rw [nv];omega)
  let m2:=rows 0 m1 ((rankBook (.constant 0) (table N R S) N).rows v)
  have stay:agree tot m2 m:=fun i hi=>(bk.2 i (by change i<t;omega)).trans (keep i hi)
  simp only [submit,Family.rows,rows_append]
  refine ⟨⟨src.mask.keep (by omega) stay,?_,?_,?_⟩,?_,?_,?_⟩
  · exact (view_stable n w tot m m2 stay (by omega)).trans src.number
  · exact (view_stable (n+w) w tot m m2 stay (by omega)).trans src.total
  · exact (view_stable (n+w+w) (equations L).length tot m m2 stay (by omega)).trans src.bits
  · have x:=add_.1;rw [h] at x
    exact (view_stable tot w t m1 m2 bk.2 (by omega)).trans x
  · have x:=add_.2.1;rw [h] at x
    exact (view_stable cur w t m1 m2 bk.2 (by omega)).trans x
  · simpa only [nv] using bk.1

end Paper7.QuadraticVerifier.BackdoorCount.Branches.State
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.State.updated


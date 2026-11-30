import Paper7.BackdoorPhysicalCountAssignment

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches.State
open Explicit Explicit.Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitBlocks.Boundary.Source
open NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat Public RankReduction.Physical.GateQueries

def pins (N A:Term k):Plan k:=times N (put (on_ N.up A.up index))
def arguments (N R S:Term k):Fin 3→Term k:=![N,R,S]
def request (N R S:Term k):Plan k:=
  let data_:=Plan.seq (interval (.constant 0) N) (.seq (pins N (size N R S)) (interval (dataAt N) (area N R S)))
  NativeGraphFrame.frame (by decide:3≤252) (fun i=>NativeGraphFrame.unary (by decide:3≤252) i (arguments N R S i)) data_
def limit (N R S:Term k):Term k:=((size N R S).plus (R.plus S)).plus (.constant 1)

theorem emitted (L:BackdoorCount.Input n r) (B:Support n) (j val:ℕ) (N R S:Term k) (v:Fin k→ℕ)
    (nv:N.eval v=n) (rv:R.eval v=r) (sv:S.eval v=(occurrences L).length):
    let raw:=payload L B j val;let m:=rows 0 (memory raw) ((book N R S).rows v)
    text_ ((limit N R S).eval v) m ((high N R S).eval v) (request N R S) v=Fields.bits (LeafSource.Original.source L B (pick B j)):=by
  classical
  let raw:=payload L B j val;let old:=memory raw;let s:=(occurrences L).length
  let sz:=size N R S;let A:=sz.eval v;let U:=(limit N R S).eval v;let C:=(high N R S).eval v
  let m:=rows 0 old ((book N R S).rows v)
  have src:Data old L B j val:=by simpa only [List.append_nil] using read_ L B j val []
  obtain ⟨rec_,kept⟩:=rank N R S v old L B j val src nv
  have eqs:(area N R S).eval v=(equations L).length:=by change (S.times R).eval v+(S.times N).eval v=_;rw [Term.times_value,Term.times_value,nv,rv,sv,eq_size]
  have base:(dataAt N).eval v=n+(n+1)+(n+1):=by change N.eval v+(N.eval v+1)+(N.eval v+1)=_;rw [nv]
  have len:A=n+(n+1)+(n+1)+(equations L).length:=by change (dataAt N).eval v+(area N R S).eval v=_;rw [base,eqs]
  have hi:C=A+(n+1)*(n+1):=by change (endRank sz N).eval v=_;rw [rank_end,nv]
  have lim:U=A+(r+s)+1:=by change A+(R.eval v+S.eval v)+1=_;rw [rv,sv]
  have mask:Line m 0 n (memAt B):=src.mask.keep (by omega : 0+n≤A) kept
  have number:view m n (n+1)=BitStream.low (n+1) j []:=(view_stable n (n+1) A old m kept (by omega)).trans src.number
  have first:text_ U m C (interval (.constant 0) N) v=Explicit.Original.allowed B:=by
    rw [interval_ (.constant 0) N U v m C (by rw [nv];omega) (by change 0+N.eval v≤C;rw [nv];omega),nv,view_ofFn]
    apply congrArg List.ofFn;funext i;exact (mask i.val i.isLt).trans (mem_at B i)
  have zbits:text_ U m C (pins N sz) v=Explicit.Original.allowed (pick B j):=by
    rw [pins,repeat_ N _ U m C v (by rw [nv];omega),nv]
    have one (i:ℕ) (hin:i<n):text_ U m C (put (on_ N.up sz.up index)) (extend v i)=[decide ((⟨i,hin⟩:Fin n)∈pick B j)]:=by
      rw [one_];apply congrArg (fun b:Bool=>[b]);rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
      exact indicated N.up sz.up index (extend v i) m C mask number (by simpa only [Term.lifted] using rec_)
        ((Term.lifted ..).trans nv) ⟨i,hin⟩ (index_value ..) (by rw [Term.lifted];exact hi.ge) (by omega)
    rw [←List.map_coe_finRange n,List.flatMap_map]
    have read (i:Fin n):text_ U m C (put (on_ N.up sz.up index)) (extend v i.val)=[decide (i∈pick B j)]:=one i.val i.isLt
    simp only [read,←List.map_eq_flatMap,List.ofFn_eq_map,Explicit.Original.allowed]
  have table_:text_ U m C (interval (dataAt N) (area N R S)) v=equations L:=by
    rw [interval_ _ _ _ _ _ _ (by rw [eqs];omega) (by rw [base,eqs];omega),base,eqs]
    exact (view_stable _ _ A old m kept (by omega)).trans src.bits
  let args:=arguments N R S
  have env:(fun i=>(args i).eval v)=![n,r,s]:=by funext i;fin_cases i <;>first |exact nv|exact rv|exact sv
  have small:∀i,(args i).eval v≤U:=by
    intro i;rw [congrFun env i];fin_cases i
    · change n≤U;omega
    · change r≤U;omega
    · change s≤U;omega
  let ps:=Plan.seq (interval (.constant 0) N) (.seq (pins N sz) (interval (dataAt N) (area N R S)))
  have full:=NativeGraphFrame.framed (by decide:3≤252) args ps v m C U small
  have pay:text_ U m C ps v=LeafSource.Original.contents L B (pick B j):=by dsimp only [ps];rw [text_,text_,first,zbits,table_];rfl
  rw [env,pay] at full;exact full

theorem printer:∃P:ReductionLanguages.Decider,∃o:Fin P.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃C e:ℕ,
    PrintsWithin P o f (fun M=>C*(M+1)^e) ∧ ∀{n r:ℕ} (L:BackdoorCount.Input n r) (B:Support n) (j val:ℕ),
    f (file L B j val)=LeafSource.Original.source L B (pick B j):=by
  let N:Term 3:=.var 0;let R:Term 3:=.var 1;let S:Term 3:=.var 2
  obtain ⟨P,o,f,A,e,clock,result_⟩:=physical (by decide:3≤252) (book N R S) (request N R S) (limit N R S) (high N R S)
  refine ⟨P,o,f,A,e,clock,?_⟩;intro n r L B j val
  let v:Fin 3→ℕ:=![n,r,(occurrences L).length]
  have z:=result_ v (payload L B j val) (Nat.zero_lt_succ _)
  have eq:=z.trans (emitted L B j val N R S v rfl rfl rfl)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word eq).trans (Fields.word_bits _))

end Paper7.QuadraticVerifier.BackdoorCount.Branches.State
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.State.printer


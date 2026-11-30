import Paper7.CircuitBlocksDeployedRows
import Paper7.CircuitBlocksBoundaryRawTopology
/-! The two incidence counts needed in the D2 geometry header are
obtained from the same real pin and link rank tables as the emitted
edge list. They are not separate input parameters. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Source Emit SharedCircuit TruthCNF NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitEncoding NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open CircuitLanguages.Relativized NativeDfsControl NativeDfsControl.Files NativeGraphQuery
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

attribute [local irreducible] NativeDfsControl.Files.Prints
set_option maxHeartbeats 650000

def rankPlan (c:Bank (Term k)) (link:Bool):Plan k:=bindRank (if link then c.lRank else c.pRank) c.n c.n (many index true)

theorem total_read (base n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ) (f:ℕ→Bool)
    (room:n.eval v+1≤U) (fits:base.eval v+(n.eval v+1)*(n.eval v+1)≤cap)
    (book:RankBoard m (base.eval v) (n.eval v) f):
    text_ U m cap (bindRank base n n (many index true)) v=Files.tally (CompactRank.count f (n.eval v)):=by
  rw [rank_bind base n n _ v m cap U f le_rfl room fits book]
  rw [many_ _ _ _ _ _ _ (by rw [index_value];exact (Ordinal.bound f _).trans (by omega)),index_value];rfl

def Partition.stat (x:Partition) (link:Bool):=if link then linkCount x.O x.P else total x.O x.P

theorem displayed_stat (link:Bool) (c:Bank (Term k)) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ) (x:Partition)
    (ready:Loaded x.O x.P Emit.dark Emit.dark m cap u (c.vals v)):
    text_ u m cap (rankPlan c link) v=tally (x.stat link):=by
  let n:=c.n.eval v
  have cn:n=(x.w+x.g)*x.b:=ready.n
  have room:n+1≤u:=by have h:x.b+2*n+1≤c.limit.eval v:=ready.small;have l:c.limit.eval v+1≤u:=ready.room;omega
  cases link with
  | false=>
    have fits:c.pRank.eval v+(n+1)*(n+1)≤cap:=ready.rankSpace _ (by simp [Bank.vals,Bank.map])
    have book:RankBoard m (c.pRank.eval v) n (flag x.O x.P):=by rw [cn];exact ready.ranks.pinRank
    apply (total_read _ _ _ _ _ _ _ room fits book).trans
    exact congrArg (fun t=>tally (CompactRank.count (flag x.O x.P) t)) cn
  | true=>
    have fits:c.lRank.eval v+(n+1)*(n+1)≤cap:=ready.rankSpace _ (by simp [Bank.vals,Bank.map])
    have book:RankBoard m (c.lRank.eval v) n (linkFlag x.O x.P):=by rw [cn];exact ready.ranks.linkRank
    apply (total_read _ _ _ _ _ _ _ room fits book).trans
    exact congrArg (fun t=>tally (CompactRank.count (linkFlag x.O x.P) t)) cn

def Partition.normal (x:Partition):=Fields.bits (withNumbers x.w x.g x.b (sourceFile x.O x.P x.output))

theorem normalized:Prints Partition.original Partition.normal:=by
  obtain ⟨D,o,f,A,e,steps,reads⟩:=Emit.normalize
  have inp:Prints Partition.original (fun x=>Fields.bits (Fields.word x.original)):=(copy Partition.original).congr (fun _=>(Fields.bits_word _).symm)
  apply inp.raw steps;intro x
  have out:=reads x.O x.P x.output [];rw [List.append_nil] at out
  exact congrArg Fields.bits out

def Partition.env (x:Partition):=values (sourceFile x.O x.P x.output).length x.w x.g x.b (Code.width x.w x.g)

theorem stat_shape (link:Bool) (x:Partition):
    text_ ((succT bareArgs.limit).eval x.env) (rows 0 (memory (sourceFile x.O x.P x.output)) (bareWork.rows x.env))
      ((top bareArgs.powers bareArgs.limit).eval x.env) (rankPlan bareArgs link) x.env=tally (x.stat link):=by
  let xs:=sourceFile x.O x.P x.output;let v:=values xs.length x.w x.g x.b (Code.width x.w x.g)
  let A:Term 5:=padded (.var 0) (.var 1) (.var 2) (.var 3)
  have bound:(input x.O x.P x.output Emit.dark Emit.dark).length≤A.eval v:=by
    have h:=input_bound x.O x.P x.output Emit.dark Emit.dark
    have dim:A.eval v=xs.length+(x.w+x.g)*x.b*8:=by
      dsimp only [A,padded,Term.plus,Term.eval,Bin.eval];rw [Term.times_value,Term.times_value];rfl
    rw [dim];simpa only [Nat.mul_comm 8 ((x.w+x.g)*x.b)] using h
  have fit:x.b≤2^Code.width x.w x.g:=by have room:=Code.room x.w x.g;have l:=x.labels;omega
  have ready:=prepared A (.var 1) (.var 2) (.var 3) (.var 4) v x.O x.P x.output Emit.dark Emit.dark rfl rfl rfl rfl fit bound
  have actual:=displayed_stat link bareArgs v _ _ _ x ready
  change text_ _ (rows 0 (memory (xs++choices Emit.dark Emit.dark)) (bareWork.rows v)) _ (rankPlan bareArgs link) v=_ at actual
  rw [extra_zeros] at actual
  exact actual

attribute [local irreducible] Partition.env bareWork bareArgs
theorem stat_file (link:Bool):Prints Partition.original (fun x=>tally (x.stat link)):=by
  obtain ⟨D,o,f,C,e,clk,write⟩:=physical (by decide:5≤252) bareWork (rankPlan bareArgs link) (succT bareArgs.limit) (top bareArgs.powers bareArgs.limit)
  have inp:Prints Partition.original (fun x=>Fields.bits (RawFamily.binarySource (by decide:5≤252) x.env (sourceFile x.O x.P x.output))):=by
    unfold Partition.env;exact normalized
  apply inp.raw clk;intro x
  exact (write x.env (sourceFile x.O x.P x.output) (Nat.zero_lt_succ _)).trans (stat_shape link x)

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.stat_file

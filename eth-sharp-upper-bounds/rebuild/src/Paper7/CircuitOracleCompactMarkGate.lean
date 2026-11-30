import Paper7.CircuitOracleCompactMarkArgs

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Preparation Control Gates

def gateOracle:=(literal 1).thenDo ((unary .args).thenDo args)
def gate:=choose looking gateOracle ordinary
def gateFee (N : ℕ):=(N+2)*(14*N+100)
theorem ordinary_run (s : Bank) (g : CircuitEncoding.Op (Fin w) n) (pos:0<s.width) (empty:s.field=0):
    let bytes:=File.gate s.width (.ordinary g)
    Reads ordinary bytes s (s.consume bytes.length) (marks (CompactFile.gate s.width (.ordinary g))) (ordinaryFee s.width):=by
  cases g with
  | constant b=>
    simpa only [File.gate,CircuitEncoding.Code.put,CompactFile.gate,CompactFile.ordinary,CompactFile.zero,marks,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,TokenMarks,List.length_cons,List.length_append,
      List.length_nil,List.cons_append,List.nil_append,List.append_assoc,CircuitEncoding.Code.field_length,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.zero_add] using
      (small s false b false false false (CircuitEncoding.Code.field s.width 0) (CircuitEncoding.Code.field s.width 0)
        (CircuitEncoding.Code.field_length ..) (CircuitEncoding.Code.field_length ..) pos empty)
  | unary f i=>
    simpa only [File.gate,CircuitEncoding.Code.put,CompactFile.gate,CompactFile.ordinary,CompactFile.ptr,CompactFile.zero,marks,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,TokenMarks,List.length_cons,List.length_append,
      List.length_nil,List.cons_append,List.nil_append,List.append_assoc,CircuitEncoding.Code.field_length,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.zero_add] using
      (small s true (f false) (f true) false false (CircuitEncoding.Code.field s.width (CircuitEncoding.Code.address i)) (CircuitEncoding.Code.field s.width 0)
        (CircuitEncoding.Code.field_length ..) (CircuitEncoding.Code.field_length ..) pos empty)
  | binary f i j=>
    simpa only [File.gate,CircuitEncoding.Code.put,CompactFile.gate,CompactFile.ordinary,CompactFile.ptr,marks,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,TokenMarks,List.length_cons,List.length_append,
      List.length_nil,List.cons_append,List.nil_append,List.append_assoc,CircuitEncoding.Code.field_length,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.zero_add] using
      (binary s (f false false) (f false true) (f true false) (f true true) (CircuitEncoding.Code.field s.width (CircuitEncoding.Code.address i))
        (CircuitEncoding.Code.field s.width (CircuitEncoding.Code.address j)) (CircuitEncoding.Code.field_length ..) (CircuitEncoding.Code.field_length ..) pos empty)

theorem queried (s : Bank) (ps : List (Arg w n)) (pos:0<s.width) (empty:s.field=0) (held:s.args=0):
    let bs:=File.gate s.width (.ask ps)
    Reads gateOracle bs s (s.consume bs.length) (marks (CompactFile.gate s.width (.ask ps)))
      (7+1+(7*ps.length+1+5+1+ps.length*(argFee s.width+2))):=by
  let k:=ps.length
  let xs:=ps.flatMap (File.arg s.width)
  let t:=s.consume 1
  let u:=((Counted.args.bump t k).consume 1)
  have tag:=literals [true] s
  have unary_:=unary_run .args k t
  have amount:u.args=ps.length:=by simp [u,t,k,Counted.bump,Bank.consume,held]
  have rest:=arguments u ps pos empty amount
  have path:=join tag (join unary_ rest)
  have len:(Fields.unary k).length=k+1:=by simp [Fields.unary]
  have eq:{(u.consume xs.length) with args:=0}=s.consume (1+(k+1+xs.length)):=by
    cases s;simp_all [u,t,k,Counted.bump,Bank.consume,Nat.sub_sub,Nat.add_assoc,Nat.add_comm 1];omega
  change Reads _ _ _ {(u.consume xs.length) with args:=0} _ _ at path
  rw [eq] at path
  simpa only [gateOracle,File.gate,CompactFile.gate,marks,TokenMarks,List.flatMap_cons,List.flatMap_nil,
    marked,List.append_nil,List.singleton_append,List.length_cons,List.length_append,show u.width=s.width from rfl,k,xs,t,len,
    List.append_assoc,show ∀a b : ℕ,1+(a+1+b)=a+1+b+1 by omega] using path

theorem gate_run (s : Bank) (g : Op w n) (N : ℕ) (pw:0<s.width) (bw:s.width≤N) (sz:(File.gate s.width g).length≤N)
    (f:s.field=0) (j:s.args=0):
    Reads gate (File.gate s.width g) s (s.consume (File.gate s.width g).length) (marks (CompactFile.gate s.width g)) (gateFee N):=by
  cases g with
  | ordinary g=>
    have branch:=select (P:=gateOracle) (Q:=ordinary) (b:=false) (ordinary_run s g pw f)
    apply more branch
    unfold ordinaryFee gateFee;nlinarith
  | ask ps=>
    have b:ps.length≤N:=by simp only [File.gate,Fields.unary,List.length_cons,List.length_append,List.length_replicate] at sz;omega
    have branch:=select (P:=gateOracle) (Q:=ordinary) (b:=true) (queried s ps pw f j)
    apply more branch
    unfold gateFee argFee
    have bound:=Nat.mul_le_mul b (show 14*s.width+19+2≤14*N+19+2 by omega)
    nlinarith only [bound,b,bw]

end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.gate_run



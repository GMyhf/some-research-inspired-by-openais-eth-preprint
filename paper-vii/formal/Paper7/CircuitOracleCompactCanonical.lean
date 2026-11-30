import Paper7.CircuitOracleCompactOriginalBytes

namespace Paper7.CircuitLanguages.Relativized.CompactOutput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CompactWords CompactMemory Gates Counter.MarkScan

theorem header_rows (c : Circuit w) (W : ℕ) (pos:0<W) (fit:CircuitEncoding.Code.width (names c).length c.gates≤W):
    let u:=(names c).length;let b:=CircuitEncoding.Code.width u c.gates
    (List.range 4).flatMap (fun r=>(List.range W).filterMap (record c W r))=Counter.MarkScan.header b u c.gates:=by
  let u:=(names c).length
  let b:=CircuitEncoding.Code.width u c.gates
  have inside:=CircuitEncoding.Code.room u c.gates
  have uf:u<2^b:=by dsimp [b];omega
  have gf:c.gates<2^b:=by dsimp [b];omega
  have zero_:(List.range W).filterMap (record c W 0)=List.replicate b true:=by simpa only [record,if_true] using unary W b fit
  have one_:(List.range W).filterMap (record c W 1)=[false]:=by simpa only [record,if_true,Nat.one_ne_zero,if_false] using single W false pos
  have two_:(List.range W).filterMap (record c W 2)=CircuitEncoding.Code.field b u:=by
    simpa only [record,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,if_false,if_true] using field W b u fit uf
  have three_:(List.range W).filterMap (record c W 3)=CircuitEncoding.Code.field b c.gates:=by
    simpa only [record,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,show (3:ℕ)≠2 by decide,if_false,if_true] using field W b c.gates fit gf
  change ([0,1,2,3]:List ℕ).flatMap _=Counter.MarkScan.header b u c.gates
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,zero_,one_,two_,three_,Counter.MarkScan.header,Fields.unary,List.append_assoc]

theorem transcript (c : Circuit w) (N : ℕ) (size_:(entries c).length≤N):
    words (N+4) (bits N) (record c (bits N))=File.write (dense c):=by
  let B:=CircuitEncoding.Code.width w c.gates
  let D:=names c
  let b:=CircuitEncoding.Code.width D.length c.gates
  let W:=bits N
  have gg:c.gates≤N:=by
    have sz:(entries c).length=(File.write c).length:=by rw [←original_bytes c,List.length_map]
    exact (File.count_fit c).trans (sz ▸ size_)
  have u:D.length≤N:=((size_eq c).trans_le (count_le ..)).trans size_
  have fit:b≤W:=by have small:=Nat.log2_le_self (D.length+c.gates+2);change (D.length+c.gates+2).log2+1≤(N+1)*4;omega
  have pos:0<W:=by dsimp [W,bits];omega
  let make:=fun t=>(List.range W).filterMap (record c W t)
  have per (p : ℕ):make (4+p)=byteAt B b D (entries c) (3*B+1) p:=by
    rw [Nat.add_comm 4];exact payload c W p pos fit
  have scanned:=stream B b D N (entries c) (3*B+1) size_
  change (List.range (N+4)).flatMap make=_
  rw [Nat.add_comm N 4,List.range_add,List.flatMap_append,List.flatMap_map,
    show (fun p=>make (4+p))=byteAt B b D (entries c) (3*B+1) from funext per,scanned,
    show (List.range 4).flatMap make=Counter.MarkScan.header b D.length c.gates from header_rows c W pos fit]
  exact Counter.MarkScan.file c

theorem emitted (c : Circuit w) (N : Term k) (v : Fin k→ℕ) (size_:N.eval v=3*(entries c).length):
    Preparation.FamilyFile.result (family N) (output N) v (memory (entries c))=File.write (dense c):=by
  rw [series c N v size_,transcript c _ (by rw [size_];omega)]

end Paper7.CircuitLanguages.Relativized.CompactOutput
#print axioms Paper7.CircuitLanguages.Relativized.CompactOutput.emitted



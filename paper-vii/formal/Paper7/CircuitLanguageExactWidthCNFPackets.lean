import Paper7.CircuitLanguageExactWidthCNFSegment
import Paper7.CircuitLanguageExactWidthCNFRead

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open DefinitionalCNF SharedCircuit CircuitEncoding ExplicitGate BitStream Relativized WordSimulation.MultiTape

def packets (w g : ℕ):{n : ℕ}→Program (CircuitEncoding.Op (Fin w)) n→ℕ→List Word
  | _,.empty,_=>[] | _,.push p op,r=>packets w g p (r+1)++[(group w r (describe op)).flatMap (clauseCode w g)]
theorem packets_count (p : Program (CircuitEncoding.Op (Fin w)) n) (g r : ℕ):(packets w g p r).length=n:=by
  induction p generalizing r with | empty=>rfl | push p op ih=>simp only [packets,List.length_append,ih,List.length_singleton]
theorem packets_body (p : Program (CircuitEncoding.Op (Fin w)) n) (g r : ℕ):
    (packets w g p r).flatten=(body p r).flatMap (clauseCode w g):=by
  induction p generalizing r with
  | empty=>rfl
  | push p op ih=>simp only [packets,List.flatten_append,ih,List.flatten_cons,List.flatten_nil,List.append_nil,
      body,List.flatMap_append]
theorem packet_at (p : Program (CircuitEncoding.Op (Fin w)) n) (g r i : ℕ) (hi:i<n):
    (packets w g p r)[i]?=some ((group w (r+(n-1-i))
      ((records p)[n-1-i]'(by rw [record_count];omega))).flatMap (clauseCode w g)):=by
  induction p generalizing r i with
  | empty=>omega
  | @push n p op ih=>
    rw [packets]
    by_cases old:i<n
    · rw [List.getElem?_append_left (by rwa [packets_count]),ih _ i old]
      have a:n+1-1-i=(n-1-i)+1:=by omega
      simp only [records,a,List.getElem_cons_succ]
      rw [show r+(n-1-i+1)=(r+1)+(n-1-i) by omega]
    · have self:i=n:=by omega
      subst i;rw [List.getElem?_append_right (by rw [packets_count]),packets_count,Nat.sub_self]
      simp only [Nat.add_sub_cancel,Nat.add_zero,records,Nat.sub_self,List.getElem_cons_zero,List.getElem?_cons_zero]

theorem pointers (p : Program (CircuitEncoding.Op (Fin w)) n) (op : Record) (member:op∈records p):
    op.x≤w+n ∧ op.y≤w+n:=by
  induction p with
  | empty=>simp [records] at member
  | @push n p z ih=>
    rcases List.mem_cons.mp member with e|h
    · subst op
      cases z with
      | constant=>simp [describe]
      | unary f x=>have hx:=Code.address_lt x;simp only [describe];omega
      | binary f x y=>have hx:=Code.address_lt x;have hy:=Code.address_lt y;simp only [describe];omega
    · obtain ⟨hx,hy⟩:=ih h;omega

theorem source_size (c : Circuit (Fin w)) :
    let B:=Code.width w c.gates;w+c.gates+B≤(source c).length:=by
  have gates_:c.gates≤c.gates*(6+2*Code.width w c.gates):=Nat.le_mul_of_pos_right _ (by omega)
  simp only [source,ExplicitFile.word,Fields.unary,List.length_append,List.length_replicate,List.length_singleton,Code.size]
  omega

theorem numeral_size (B x : ℕ):(numeral B x).length=B:=by rw [numeral,NativeBinary.low_digits,List.length_ofFn]
theorem head_size (n : ℕ):(head n).length≤2*n+3:=by
  have upper:=width_small (n+1)
  simp only [head,Fields.unary,List.length_append,List.length_replicate,List.length_singleton,numeral_size];omega
theorem var_size (x : Name) (w g : ℕ):(varCode w g x).length≤w+g+1:=by
  have W:=width_small w;have G:=width_small g
  cases x <;>simp only [varCode,List.length_cons,numeral_size] <;>omega

theorem flat_size {α : Type} (xs : List α) (f : α→Word) (B : ℕ) (each:∀x∈xs,(f x).length≤B):
    (xs.flatMap f).length≤xs.length*B:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    have x:=each a (List.mem_cons_self ..)
    have z:=ih (fun q h=>each q (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul];omega

theorem clause_size (w g : ℕ) (C : Clause Name) (small:C.length≤3):
    (clauseCode w g C).length≤3*(w+g+3)+2:=by
  have h:=flat_size C (literalCode w g) (w+g+3) (fun p _=>by
    have v:=var_size p.1 w g;simp only [literalCode,List.length_append,List.length_singleton];omega)
  have mul_:=Nat.mul_le_mul_right (w+g+3) small
  simp only [clauseCode,List.length_append,List.length_singleton];omega

theorem group_size (w g r : ℕ) (op : Record):((group w r op).flatMap (clauseCode w g)).length≤12*(w+g+5):=by
  have h:(group w r op).length≤4 ∧ ∀s∈group w r op,s.length≤3:=by
    obtain ⟨t,u,a,b,c,d,x,y⟩:=op
    cases t <;>cases u <;>simp [group]
  have sz:=flat_size (group w r op) (clauseCode w g) _ (fun z hz=>clause_size w g z (h.2 z hz))
  have ub:=Nat.mul_le_mul_right (3*(w+g+3)+2) h.1;omega

def rows_ (c : Circuit (Fin w)):List Word:=[head w,head c.gates]++packets w c.gates c.table 0++
  [clauseCode w c.gates [(route w 0 (Code.address c.output),true)],[false]]
theorem rows_bytes (c : Circuit (Fin w)):(rows_ c).flatten=IndexedCNF.file.bits ⟨w,c.gates,CircuitEncoding.formula c⟩:=by
  rw [←canonical,selected]
  simp only [rows_,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,packets_body,file,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_assoc]
theorem rows_count (c : Circuit (Fin w)):(rows_ c).length=c.gates+4:=by
  simp only [rows_,List.length_append,packets_count,List.length_cons,List.length_nil];omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.rows_bytes
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.packet_at


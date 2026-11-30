import Paper7.NativeDfsFileOperations
/-! Consume the first delimited unary record of a data-dependent
mesh list, preserving every remaining record and its delimiters. -/
namespace Paper7.NativeDfsControl.Files
open NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public CircuitLanguages.Preparation CircuitLanguages

theorem unaryHead {α:Type u} (n:α→ℕ) (tail:α→Word):Prints (fun x=>Fields.unary (n x)++tail x) (fun x=>tally (n x)):=by
  let p:Plan 2:=many index true
  apply primitive _ _ (tagged source p);intro i
  let x:=Fields.unary (n i)++tail i;let N:=x.length
  have bound:n i≤N:=by change n i≤(Fields.unary (n i)++tail i).length;rw [List.length_append,ResidueSegments.unary_length];omega
  have seen:=unary_within (n:=n i) (xs:=tail i) (original x) (N+1) (N+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) p
  apply seen.1.trans
  rw [show p=many index true from rfl,many_ index true _ _ _ _ (by rw [index_value];omega),index_value];rfl

theorem unaryTail {α:Type u} (n:α→ℕ) (tail:α→Word):Prints (fun x=>Fields.unary (n x)++tail x) tail:=by
  let p:Plan 2:=(rest source).copy_
  apply primitive _ _ (tagged source p);intro i
  let x:=Fields.unary (n i)++tail i;let N:=x.length
  have seen:=unary_within (n:=n i) (xs:=tail i) (original x) (N+1) (N+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) p
  apply seen.1.trans;exact (seen.2.raise (Nat.le_succ _)).copied (N+1) (by have:=seen.2.room;omega)

theorem unarySplit {α:Type u} (n:α→ℕ) (tail:α→Word):
    Prints (fun x=>Fields.unary (n x)++tail x) (fun x=>pair (tally (n x)) (tail x)):=
  (unaryHead n tail).both (unaryTail n tail)
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.unarySplit

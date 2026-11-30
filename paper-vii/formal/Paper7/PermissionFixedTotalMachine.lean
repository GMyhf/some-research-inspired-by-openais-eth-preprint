import Paper7.PermissionFixedSyntaxMemory

/-! The compact interpreter is total on every complete string of opcode and
output fields of its declared size. The final syntax mask handles incorrect
operands in every row, even when the bad row cannot reach the output. -/
namespace Paper7.PermissionFixedTotalMachine
open SharedCircuit UniversalCodec UniversalSemantics PermissionFixedSyntax PermissionFixedOpcodeTable PermissionFixedGateStep
open PermissionFixedProgramBytes PermissionFixedProgramMachine PermissionFixedSyntaxScan PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree NativeBinary
open CircuitLanguages.Preparation CircuitLanguages.Preparation.ResidueVerdict
open scoped Classical
def out (S B:Term d):=dest S B S
def flag (S B:Term d):=next (out S B)
def guard (S B:Term d):Family d:=((valid_ S B).compile (flag S B)).source (flag S B)
def program (S B:Term d):Family d:=.seq (kernel S B) (.seq (guard S B) (combine (out S B) (·&&·)))
def witness (d:Desc s) (x:Fin s→Bool):Prop:=∃(p:Program (BoolGate (Fin s)) s) (o:Fin s),
    (∀i:Fin (s+1),d i=UniversalOutput.description p o i.val) ∧ p.run (BoolGate.interpret x) o=true 
theorem evaluated (S B:Term k) (v:Fin k→ℕ) (desc:Desc (S.eval v)) (x:Fin (S.eval v)→Bool) (width_:B.eval v=width (S.eval v)):
    let m:=memory (file (S.eval v) (width (S.eval v)) desc x)
    rows 0 m ((program S B).rows v) ((out S B).eval v)=decide (witness desc x):=by
  let s:=S.eval v;let m:=memory (file s (width s) desc x);let raw:=rows 0 m ((kernel S B).rows v)
  let n:=(out S B).eval v;let b:=B.eval v;let f:=(flag S B).eval v;let mid:=rows 0 raw ((guard S B).rows v)
  have dv:n=R s b+s:=(terms S B S v).2.2.2
  have fv:f=n+1:=rfl
  have bank:=PermissionFixedSyntaxMemory.opcodes S B v desc x width_
  have meaning:=original S B v raw f desc (show R s b≤f by omega) bank
  have syntax_:=((valid_ S B).compiled (flag S B) v raw)
  have guard_:Works f (guard S B) (flag S B) v raw (decide (Legal desc)):=
    PermissionExposedRowLocation.checked _ _ _ _ _ (PermissionExposedPackingFormula.equal syntax_ meaning) le_rfl
  obtain ⟨ok,keep⟩:=guard_ raw (fun _ _=>rfl)
  have g:mid f=decide (Legal desc):=ok
  have prev:mid n=raw n:=keep n (by omega)
  have z:=singleton (out S B) (flag S B) (out S B) (·&&·) v mid
  change rows 0 m (_++(_++_)) _=_;rw [rows_append,rows_append]
  change rows 0 mid ((combine (out S B) (·&&·)).rows v) _=_ 
  rw [show rows 0 mid ((combine (out S B) (·&&·)).rows v) ((out S B).eval v)=(mid n && mid f) from z.1,prev,g]
  apply Bool.eq_iff_iff.mpr;rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  have run (p:Program (BoolGate (Fin s)) s) (o:Fin s)
      (src:∀i:Fin (s+1),desc i=UniversalOutput.description p o i.val):raw n=p.run (BoolGate.interpret x) o:=by
    have same:desc=(fun i:Fin (s+1)=>UniversalOutput.description p o i.val):=funext src
    have word:m=memory (actual p o x):=by dsimp only [m,actual];rw [same]
    have val:=executed S B v s rfl width_ p o x
    dsimp only [raw];rw [word,dv,show b=width s from width_];exact val
  constructor
  · rintro ⟨h,p,o,src⟩;exact ⟨p,o,src,(run p o src).symm.trans h⟩
  · rintro ⟨p,o,src,h⟩;exact ⟨(run p o src).trans h,⟨p,o,src⟩⟩
theorem malformed (S B:Term k) (v:Fin k→ℕ) (desc:Desc (S.eval v)) (x:Fin (S.eval v)→Bool)
    (width_:B.eval v=width (S.eval v)) (bad:¬Legal desc):
    rows 0 (memory (file _ _ desc x)) ((program S B).rows v) ((out S B).eval v)=false:=by
  rw [evaluated S B v desc x width_];apply decide_eq_false;rintro ⟨p,o,src,_⟩;exact bad ⟨p,o,src⟩
#print axioms evaluated
#print axioms malformed
end Paper7.PermissionFixedTotalMachine

import Paper7.FinitePrecisionUniversalStage
import Paper7.FinitePrecisionStreamBox

/-! Starting from s alone, construct the original universal verifier in row
order. The loop accounts for actual options, individual descriptor columns,
AST compilation, gate translation, both index remappings, and the address
table carried into the next row. Then emit the parsed indexed bit file. -/

namespace Paper7.UniversalGenerator
open SharedCircuit UniversalCodec UniversalExecution TruthComposition BooleanExpressions BitStream

structure Scan (s n:ℕ) where
  state : State (Input s) n
  options : ℕ
  digits : ℕ
  steps : ℕ

def run (s:ℕ) : (n:ℕ)→n≤s→Scan s n
  | 0,_=>⟨initial _,0,0,1⟩
  | n+1,hn=>
    let prev:=run s n (by omega)
    let tab:=row s n
    let r:=makeStep prev.state (fun j=>.inl (⟨n,by omega⟩,j)) Sum.inr tab
    ⟨r.state,prev.options+tab.options,prev.digits+tab.digitVisits,prev.steps+r.steps⟩

theorem run_state (s n:ℕ) (hn:n≤s) : (run s n hn).state=build s n hn := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (makeStep (run s n (by omega)).state _ _ (row s n)).state=_
    rw [make_state _ (by omega),ih];rfl

def candidates (s:ℕ):=2+s+s^2
def limit (s:ℕ):=9*rowLimit s s+(s+1)

theorem run_work (s n:ℕ) (hn:n≤s) : (run s n hn).options≤n*candidates s ∧
    (run s n hn).digits=(run s n hn).options*width s ∧ (run s n hn).steps≤1+n*limit s := by
  induction n with
  | zero=>simp [run]
  | succ n ih=>
    let p:=run s n (by omega)
    let d:=fun j:Fin (width s)=>Sum.inl (β:=Fin s) ((⟨n,by omega⟩:Fin (s+1)),j)
    have prev:=ih (by omega)
    change p.options≤_ ∧ p.digits=p.options*_ ∧ p.steps≤_ at prev
    change p.options+(row s n).options≤_ ∧ p.digits+(row s n).digitVisits=
      (p.options+(row s n).options)*_ ∧ p.steps+(makeStep p.state d Sum.inr (row s n)).steps≤_
    have h:=make_work p.state (by omega:n≤s) d Sum.inr
    have c:2+s+n^2≤candidates s:=Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _
    have r:rowLimit s n≤rowLimit s s:=Nat.add_le_add_right (Nat.mul_le_mul_right _ c) _
    have out:(makeStep p.state d Sum.inr (row s n)).steps≤limit s:=
      h.trans (Nat.add_le_add (Nat.mul_le_mul_left 9 r) (by omega))
    have rc:=congrArg Row.options (row_spec s n (by omega))
    have rd:=congrArg Row.digitVisits (row_spec s n (by omega))
    dsimp only at rc rd
    refine ⟨?_,?_,?_⟩
    · rw [rc,Nat.succ_mul];exact Nat.add_le_add prev.1 c
    · rw [rc,rd,prev.2.1];exact (Nat.add_mul ..).symm
    · exact (Nat.add_le_add prev.2.2 out).trans_eq (by rw [Nat.succ_mul];omega)

structure Emission (I:Type) where
  value : Circuit I
  steps : ℕ

def finish (s:ℕ) (p:State (Input s) s) (f:Final (Fin (width s)⊕Fin s)) : Emission (Input s):=
  let e:Expr (Input s⊕Fin p.length):=.and (.input (.inr p.valid)) (f.output.map (Sum.elim
    (fun j=>.inl (.inl (Fin.last s,j))) (fun i=>.inr (p.values i))))
  let a:=emit e
  let c:=IndexedInlining.copy p.body id a.value.body
  let v:=IndexedInlining.asApp c
  ⟨⟨v.length,v.body,v.fresh a.value.output⟩,a.steps+c.visits+c.links⟩

def finalLimit (s:ℕ):=s*(4*width s+7)+4

theorem finish_steps (s:ℕ) (p:State (Input s) s) :
    (finish s p (selects (List.finRange s))).steps≤6*finalLimit s := by
  rw [final_spec]
  let e:=UniversalOutput.finishExpr s p
  let a:=emit e
  let c:=IndexedInlining.copy p.body id a.value.body
  change a.steps+c.visits+c.links≤_
  have wc:=IndexedInlining.work p.body id a.value.body
  change c.visits=a.value.length ∧ c.links≤2*a.value.length at wc
  have we:=emit_steps e
  change a.steps≤3*a.value.length at we
  have len:a.value.length≤finalLimit s:=by
    change (emit (UniversalOutput.finishExpr s p)).value.length≤_
    rw [emit_value,ofExpr_length]
    simp only [UniversalOutput.finishExpr,Expr.charge,Expr.charge_map,finalLimit]
    have h:=UniversalOutput.selector_cost s;omega
  omega

def generated (s:ℕ) : Circuit (Input s)×ℕ×ℕ×ℕ:=
  let p:=run s s le_rfl
  let f:=selects (List.finRange s)
  let a:=finish s p.state f
  (a.value,p.options+f.options,p.digits+f.digitVisits,p.steps+a.steps)

theorem generated_value (s:ℕ) : (generated s).1=UniversalOutput.verifier s := by
  change (finish s (run s s le_rfl).state (selects _)).value=_
  rw [run_state,final_spec]
  let p:=build s s le_rfl
  let e:=UniversalOutput.finishExpr s p
  let view (a:Circuit (Input s⊕Fin p.length)) : Circuit (Input s):=
    let v:=TruthInlining.expand p.body id a.body
    ⟨v.length,v.body,v.fresh a.output⟩
  let a:=emit e
  let out (v:Appended (Input s) p.length a.value.length) : Circuit (Input s):=⟨v.length,v.body,v.fresh a.value.output⟩
  calc
    _=view a.value:=congrArg out (IndexedInlining.copied p.body id a.value.body)
    _=_:=congrArg view (emit_value e)

theorem generated_work (s:ℕ) :
    (generated s).2.1≤s*(candidates s+1) ∧
    (generated s).2.2.1=(generated s).2.1*width s ∧
    (generated s).2.2.2≤1+s*limit s+6*finalLimit s := by
  have h:=run_work s s le_rfl
  have z:=finish_steps s (run s s le_rfl).state
  change _+_≤_ ∧ _+_ = (_+_)*_ ∧ _+_≤_
  have a:=congrArg Final.options (final_spec s)
  have b:=congrArg Final.digitVisits (final_spec s)
  dsimp only at a b
  rw [a,b,Nat.add_mul,Nat.mul_add,Nat.mul_one,h.2.1]
  omega

def bitsFile (s:ℕ) : Tape :=
  (BitStream.circuit ((address _).via (SerializedBox.universalNames s))).bits (generated s).1

theorem indexed_file (s:ℕ) : let a:=(address _).via (SerializedBox.universalNames s)
    (BitStream.circuit a).parse (bitsFile s)=some (UniversalOutput.verifier s,[]) ∧
    (bitsFile s).length≤circuitBound (UniversalOutput.verifier s).length (addressWidth ((s+1)*width s+s)) := by
  have h:bitsFile s=SerializedBox.universal s:=by unfold bitsFile SerializedBox.universal;rw [generated_value]
  rw [h];exact SerializedBox.universal_file s

#print axioms generated_value
#print axioms generated_work
#print axioms indexed_file
end Paper7.UniversalGenerator

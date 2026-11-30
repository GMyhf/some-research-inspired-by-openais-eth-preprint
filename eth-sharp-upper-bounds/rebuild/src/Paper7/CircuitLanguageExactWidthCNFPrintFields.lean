import Paper7.CircuitLanguageExactWidthCNFNumbers
import Paper7.CircuitLanguageExactWidthCNFRows
import Paper7.CircuitOracleWitnessRowPlan

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open DefinitionalCNF BitStream Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CompactWords CompactMemory WitnessFields QuerySegments

def bitField (f : Formula k):WitnessFields.Field k:=⟨.constant 1,fun _=>f⟩
theorem bit_fits (f : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool):Fits (bitField f) v m [f.value v m]:=by
  refine ⟨rfl,?_⟩;intro i hi
  have zero:i.eval v=0:=by change i.eval v<1 at hi;omega
  simp only [bitField,zero,List.getElem_cons_zero]

def chooseTerm (a b yes no_ : Term k):Term k:=
  let yesBit:Term k:=(Term.constant 1).minus ((Term.constant 1).minus (b.minus a))
  (yes.times yesBit).plus (no_.times ((Term.constant 1).minus yesBit))
theorem term_choice (a b yes no_ : Term k) (v : Fin k→ℕ):
    (chooseTerm a b yes no_).eval v=if a.eval v<b.eval v then yes.eval v else no_.eval v:=by
  simp only [chooseTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.minus]
  by_cases h:a.eval v<b.eval v
  · rw [if_pos h,show 1-(b.eval v-a.eval v)=0 by omega];simp
  · rw [if_neg h,show b.eval v-a.eval v=0 by omega];simp

def variableField (N size addr : Term k) (tag : Bool):WitnessFields.Field k:=append (lit [tag]) (lowField N size addr)
theorem variable_fits (N s a : Term k) (q : Bool) (v : Fin k→ℕ) (m raw : ℤ→Bool) {b : ℕ} (H:Ready raw m (N.eval v) b)
    (small:a.eval v≤bits (N.eval v)+1) (bound:s.eval v≤bits (N.eval v)+1):
    Fits (variableField N s a q) v m (q::numeral (s.eval v) (a.eval v)):=by
  exact appended (literal [q] v m) (low_value N s a v m raw H small bound)

def routedField (N w vw vg r a : Term k):WitnessFields.Field k:=
  let f:=variableField N vw a false
  let g:=variableField N vg (r.plus (a.minus w)) true
  ⟨chooseTerm a w f.length g.length,fun i=>QuerySegments.before a w (f.bit i) (g.bit i)⟩

theorem route_fits (N w vw vg r a : Term k) (v : Fin k→ℕ) (m raw : ℤ→Bool) {b g : ℕ} (H:Ready raw m (N.eval v) b)
    (pw:vw.eval v=addressWidth (w.eval v)) (gw:vg.eval v=addressWidth g)
    (small:a.eval v≤2*(N.eval v)+1) (rb:r.eval v≤N.eval v+1)
    (sw:vw.eval v≤N.eval v+1) (sg:vg.eval v≤N.eval v+1):
    Fits (routedField N w vw vg r a) v m (varCode (w.eval v) g (route (w.eval v) (r.eval v) (a.eval v))):=by
  have p:=variable_fits N vw a false v m raw H (by unfold bits;omega) (by unfold bits;omega)
  have t:=variable_fits N vg (r.plus (a.minus w)) true v m raw H (by change r.eval v+(a.eval v-w.eval v)≤_;unfold bits;omega) (by unfold bits;omega)
  rw [pw] at p;rw [gw] at t
  by_cases prim:a.eval v<w.eval v
  · simp only [routedField,Fits,term_choice,QuerySegments.before_value,prim,if_true,route,varCode]
    exact p
  · simp only [routedField,Fits,term_choice,QuerySegments.before_value,prim,if_false,route,varCode]
    exact t

def fieldsOf (f : α→WitnessFields.Field k):List α→WitnessFields.Field k
  | []=>lit [] | a::s=>append (f a) (fieldsOf f s)
theorem fields_fit (s : List α) (f : α→WitnessFields.Field k) (words : α→Word) (v : Fin k→ℕ) (m : ℤ→Bool)
    (ok:∀a∈s,Fits (f a) v m (words a)):
    Fits (fieldsOf f s) v m (s.flatMap words):=by
  induction s with
  | nil=>exact literal [] v m
  | cons a s ih=>exact appended (ok a (List.mem_cons_self ..)) (ih (fun q h=>ok q (List.mem_cons_of_mem _ h)))

inductive Port where | left | right | out
inductive Sign where | literal (b : Bool) | truth (i : Fin 4)
abbrev Pattern:=List (List (Port×Sign))

def litField (x : WitnessFields.Field k×Formula k):WitnessFields.Field k:=append (append (lit [true]) x.1) (bitField x.2)
def clauseField (f : Port→WitnessFields.Field k) (t : Sign→Formula k) (cl : List (Port×Sign)):WitnessFields.Field k:=
  append (append (lit [true]) (fieldsOf (fun p=>litField (f p.1,t p.2)) cl)) (lit [false])
def formulaField (f : Port→WitnessFields.Field k) (t : Sign→Formula k) (F : Pattern):WitnessFields.Field k:=fieldsOf (clauseField f t) F

def described (f : Port→Name) (t : Sign→Bool) (C : Pattern):CNF Name:=C.map (fun cl=>cl.map (fun p=>(f p.1,t p.2)))
theorem formula_fits (w g : ℕ) (f : Port→WitnessFields.Field k) (t : Sign→Formula k) (value : Port→Name) (sign : Sign→Bool)
    (F : Pattern) (v : Fin k→ℕ) (m : ℤ→Bool) (vars:∀p,Fits (f p) v m (varCode w g (value p)))
    (truth:∀s,(t s).value v m=sign s):
    Fits (formulaField f t F) v m ((described value sign F).flatMap (clauseCode w g)):=by
  simp only [formulaField,described,List.flatMap_map]
  apply fields_fit
  intro cl _
  change Fits _ _ _ ([true]++((cl.map (fun p=>(value p.1,sign p.2))).flatMap (literalCode w g))++[false])
  apply appended _ (literal [false] v m);apply appended (literal [true] v m)
  rw [List.flatMap_map]
  apply fields_fit;intro p _
  have last_:=bit_fits (t p.2) v m;rw [truth] at last_
  exact appended (appended (literal [true] v m) (vars p.1)) last_

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.formula_fits
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.route_fits


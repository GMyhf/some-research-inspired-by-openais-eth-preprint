import Paper7.CircuitOracleUnaryUPQuery
import Paper7.CircuitOracleQuerySegmentGrid
import Paper7.CircuitOracleSingleFileAsk

namespace Paper7.CircuitLanguages.Relativized.UnaryUP
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree QuerySegments ReductionLanguages Preparation Cuboid
open NativeBoolean.BinaryCode
open scoped Classical

def inputSize:Term 1:=.var 0
def rowCount:Term 1:=inputSize.plus (.constant 1)
def byWidth (e : ℕ):Term 1:=(inputSize.plus inputSize).plus (.constant (2*(Fields.natField e).length+2))
def guard (e : ℕ):=guard_ e inputSize.up (last 1)
def parts_ (e : ℕ):=parts e (last 1)
def layout (e : ℕ):=template (guard e) (parts_ e)
def program (e : ℕ):Family 1:=.seq .empty (PairGrid.paint rowCount (byWidth e) (layout e))
def selection (e : ℕ):=PairGrid.selection rowCount (byWidth e) (layout e)
def query (e : ℕ) (x : Input):=FamilyFile.original (program e) (selection e) x
def clean {W : ℕ} (u : ℕ) (y : Fin W→Bool):Prop:=∀i : Fin W,u ≤ i.val→y i=false

theorem paired_guard (e : ℕ) (x : Input) (y : Fin (width e x.1)→Bool) (t : ℕ):
    let v:Fin 1→ℕ:=fun _=>(pair x y).1
    (guard e).value (extend v t) (rawPair x y)=true ↔ t=x.1 ∧ clean (x.1^e) y:=by
  let v:Fin 1→ℕ:=fun _=>(pair x y).1
  have N:inputSize.up.eval (extend v t)=mass e x.1:=by rw [Term.lifted];change x.1+1+(x.1+width e x.1)=x.1+1+x.1+width e x.1;omega
  change (guard e).value (extend v t) (rawPair x y)=true ↔ _
  rw [guard,checked,N,last_at]
  constructor
  · rintro ⟨eq,zeros⟩;have same: t=x.1:=(mass_inj e eq).symm
    refine ⟨same,?_⟩;subst t
    intro i ge
    have j:i.val-x.1^e<width e x.1-x.1^e:=by have:=i.isLt;omega
    have z:=zeros _ j
    rw [show x.1+1+x.1+x.1^e+(i.val-x.1^e)=x.1+1+x.1+i.val by omega,pair_choice] at z
    exact z
  · rintro ⟨rfl,zeros⟩
    refine ⟨rfl,?_⟩
    intro j hj
    let i:Fin (width e x.1):=⟨x.1^e+j,by omega⟩
    have pos:x.1+1+x.1+x.1^e+j=x.1+1+x.1+i.val:=by dsimp [i];omega
    rw [pos,pair_choice];exact zeros i (by dsimp [i];omega)

theorem guards_length (m : ℤ→Bool) (base : ℤ) (ls : List (ℕ×ℕ)):(Guarded.fields m base ls).length≤ls.length:=by
  induction ls with
  | nil=>rfl
  | cons p ps ih=>
    simp only [Guarded.fields,List.length_cons];split <;>(try simp only [List.length_cons]) <;>omega

theorem bounded (e : ℕ):∃a b,∀x,(query e x).length≤a*(x.1+1)^b:=by
  let h:=2*(Fields.natField e).length+2
  have p:PolyBound (fun n=>(n+1)*(n+n+h)):=
    (PolyBound.identity.add (PolyBound.constant 1)).mul ((PolyBound.identity.add PolyBound.identity).add (PolyBound.constant h))
  obtain ⟨a,b,l⟩:=p
  refine ⟨a,b,?_⟩;intro x
  have seen:=guards_length (Interpreter.rows 0 (Streaming.sym false (Fields.bits x)) ((program e).rows (fun _=>x.1))) 0
    ((selection e).pairs (fun _=>x.1))
  have size:((selection e).pairs (fun _=>x.1)).length=(x.1+1)*(x.1+x.1+h):=by
    simp only [selection,PairGrid.selection,FamilyFile.Selection.pairs,List.length_map,List.length_range,
      rowCount,byWidth,Term.times_value,Term.plus,Term.eval,Bin.eval,inputSize,h]
  exact (seen.trans_eq size).trans (l x.1)

theorem paired (e : ℕ) (x : Input) (y : Fin (width e x.1)→Bool):
    let fit:x.1^e≤width e x.1:=Nat.pow_le_pow_left (Nat.le_succ _) _
    query e (pair x y)=if clean (x.1^e) y then raw (Fields.natField e++Fields.bits x)
      (List.ofFn (fun i : Fin (x.1^e)=>y (Fin.castLE fit i))) else []:=by
  classical
  let a:=pair x y
  let N:=a.1
  let v:Fin 1→ℕ:=fun _=>N
  let H:=N+N+(2*(Fields.natField e).length+2)
  let W:=width e x.1
  let u:=x.1^e
  let fit:u≤W:=Nat.pow_le_pow_left (Nat.le_succ _) _
  let addr:=raw (Fields.natField e++Fields.bits x) (List.ofFn (fun i : Fin u=>y (Fin.castLE fit i)))
  let m:=rawPair x y
  let row:=fun t=>(List.range H).filterMap (fun j=>if (guard e).value (extend v t) m then ((parts_ e).flatMap (Part.word (extend v t) m))[j]? else none)
  have shape:query e a=(List.range (N+1)).flatMap row:=emitted rowCount (byWidth e) (guard e) (parts_ e) v m
  have sum:N=x.1+1+(x.1+W):=rfl
  have normalized:x.1<N+1:=by omega
  have bound:addr.length≤H:=by
    rw [raw_size,List.length_append,show (Fields.bits x).length=x.1 from List.length_ofFn,List.length_ofFn]
    dsimp [H];omega
  have target:((parts_ e).flatMap (Part.word (extend v x.1) m))=addr:=true_word e (last 1) (extend v x.1) x y (last_at v x.1)
  have rest (j : ℕ) (_:j<N+1) (ne:j≠x.1):row j=[]:=by
    have tag:(guard e).value (extend v j) m=false:=Bool.eq_false_iff.mpr (fun z=>ne ((paired_guard e x y j).mp z).1)
    simp [row,tag]
  rw [shape,one_row row x.1 (N+1) normalized rest]
  change row x.1=(if clean u y then addr else [])
  by_cases zeros:clean u y
  · have good: (guard e).value (extend v x.1) m=true:=(paired_guard e x y x.1).mpr ⟨rfl,zeros⟩
    rw [if_pos zeros];simp only [row,good,ite_true,target];exact filter_slots addr H bound
  · have bad: (guard e).value (extend v x.1) m=false:=Bool.eq_false_iff.mpr (fun h=>zeros ((paired_guard e x y x.1).mp h).2)
    rw [if_neg zeros];simp [row,bad]

end Paper7.CircuitLanguages.Relativized.UnaryUP
#print axioms Paper7.CircuitLanguages.Relativized.UnaryUP.paired





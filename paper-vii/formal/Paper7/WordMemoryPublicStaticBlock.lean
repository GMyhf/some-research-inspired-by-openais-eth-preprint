import Paper7.WordMemoryPublicSwapTemplate

/-! Relocatable finite row code for a supplied original processor block.
The operand and destination coordinates are terms in the actual public
parameters, and each original gate has precisely one emitted row. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Static
open Std.Sat (AIG)
open MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open Bitonic.PublicAIG.Render (offset lutGate)

structure Wire (k : ℕ) where
  addr : Term k
  neg : Bool
def Wire.at_ (x : Wire k) (v : Fin k → ℕ):Sig:=⟨x.addr.eval v,x.neg⟩
structure Net (k : ℕ) (O : Type) where
  code : Family k
  out : O → Wire k

def one (d : Term k) (f : Bool → Bool → Bool) (p q : Wire k):Family k:=
  lutGate d p.addr q.addr f p.neg q.neg
def constant (d : Term k) (b : Bool):Family k:=
  .gate (.constant 0) (.constant 0) d (mask (fun _ _=>b))

def together : List (Family k) → Family k
  | []=>.empty
  | x::xs=>.seq x (together xs)
theorem collected (cs : List (Family k)) (v : Fin k → ℕ):
    (together cs).rows v=cs.flatMap (fun f=>f.rows v):=by
  induction cs with | nil=>rfl | cons c cs ih=>simp only [together,Family.rows,ih,List.flatMap_cons]

def declaration {n : ℕ} (G : AIG (Fin n)) (p : Fin n → Wire k) (b : Term k) (i : Fin G.decls.size):Family k:=
  let dst:=offset b i.val
  match G.decls[i.val] with
  | .false=>constant dst false
  | .atom a=>one dst (fun c _=>c) (p a) (p a)
  | .gate l r=>one dst (· && ·) ⟨offset b l.gate,l.invert⟩ ⟨offset b r.gate,r.invert⟩

theorem declaration_row {n : ℕ} (G : AIG (Fin n)) (p : Fin n → Wire k) (b : Term k)
    (v : Fin k → ℕ) (i : Fin G.decls.size):
    (declaration G p b i).rows v=[aigGate G (fun j=>(p j).at_ v) (b.eval v) i]:=by
  unfold declaration aigGate
  cases h:G.decls[i.val] <;>rfl

theorem numeric_prefix {n : ℕ} (f : Fin n → Interpreter.Row) (s : ℕ) (fit:s ≤ n):
    prefixRows f s fit=(List.ofFn f).take s:=by
  induction s with
  | zero=>rfl
  | succ s ih=>
    rw [prefixRows,ih (by omega),List.take_succ_eq_append_getElem (by simpa using fit),List.getElem_ofFn]

def compile : {I O : Type} → Block I O → (I → Wire k) → Term k → Net k O
  | _,_,.wire f,p,_=>⟨.empty,p ∘ f⟩
  | _,_,.constant val,_,b=>⟨constant b val,fun _=>⟨b,false⟩⟩
  | _,_,.binary f i j,p,b=>⟨one b f (p i) (p j),fun _=>⟨b,false⟩⟩
  | _,_,.seq a c,p,b=>
    let s:=compile a p b
    let t:=compile c s.out (offset b a.gates)
    ⟨.seq s.code t.code,t.out⟩
  | _,_,.fork a c,p,b=>
    let s:=compile a p b
    let t:=compile c p (offset b a.gates)
    ⟨.seq s.code t.code,Sum.elim s.out t.out⟩
  | _,_,.aig G ins out,p,b=>
    ⟨together (List.ofFn (declaration G (p ∘ ins) b)),fun i=>⟨offset b (out i).gate,(out i).invert⟩⟩

theorem exact_ {I O : Type} (c : Block I O) (p : I → Wire k) (base : Term k) (v : Fin k → ℕ):
    let F:=compile c p base
    let B:=lower c (fun i=>(p i).at_ v) (base.eval v)
    F.code.rows v=B.body ∧ (fun j=>(F.out j).at_ v)=B.out:=by
  induction c generalizing base with
  | wire f=>exact ⟨rfl,rfl⟩
  | constant b=>exact ⟨rfl,rfl⟩
  | binary f i j=>exact ⟨rfl,rfl⟩
  | seq a c ha hc=>
    obtain ⟨first_,wires⟩:=ha p base
    obtain ⟨last,out⟩:=hc (compile a p base).out (offset base a.gates)
    change (compile a p base).code.rows v ++
       (compile c (compile a p base).out (offset base a.gates)).code.rows v=_ ∧ _
    rw [first_,last]
    change _ ++ (lower c _ _).body=_ ++ (lower c _ _).body ∧ _
    rw [wires] at out ⊢
    exact ⟨rfl,out⟩
  | fork a c ha hc=>
    obtain ⟨first_,left_⟩:=ha p base
    obtain ⟨last,right_⟩:=hc p (offset base a.gates)
    change (compile a p base).code.rows v ++
       (compile c p (offset base a.gates)).code.rows v=_ ∧ _
    rw [first_,last]
    exact ⟨rfl,funext (fun z=>Sum.casesOn z (fun i=>congrFun left_ i) (fun i=>congrFun right_ i))⟩
  | aig G ins out=>
    refine ⟨?_,rfl⟩
    rw [compile,lower,collected,numeric_prefix,List.take_of_length_le (by simp)]
    rw [List.ofFn_eq_map,List.flatMap_map]
    simp only [declaration_row]
    rw [←List.map_eq_flatMap,List.ofFn_eq_map]
    rfl

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Static
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Static.exact_

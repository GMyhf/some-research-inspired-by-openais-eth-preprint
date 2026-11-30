import Paper7.WilliamsTableauFields

noncomputable section
namespace Paper7.WilliamsTableau
open WilliamsHierarchy CircuitEncoding MainUniform MainUniform.Numbers MainUniform.SumDispatch
open NativeDfsControl NativeDfsControl.Files
structure Instance where
  exponent:ℕ
  x:Word
  code_:Word
  room:x.length≤2^exponent
namespace Instance
def h (I:Instance):ℕ:=I.exponent+1
def d (I:Instance):ℕ:=I.exponent+2
def T (I:Instance):ℕ:=2^I.exponent
def source (I:Instance):Word:=pair (tally I.exponent) (pair I.x I.code_)
def witness (I:Instance) (p:Program):Wire p I.h I.d:=Evaluator.tape I.code_ p I.h I.d
def row (I:Instance) (p:Program) (t:Cell I.h):Row p I.d:=decodeRow (I.witness p) t
theorem time_room (I:Instance):I.T<2^I.h:=Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
theorem area (I:Instance):2*I.T<2^I.d:=by unfold T d;rw [←pow_succ'];exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
end Instance
namespace Access
variable {α:Type} {s:α→Word} {I:α→Instance}
theorem exponent (src:Computes s (Instance.source∘I)):N s (Instance.exponent∘I):=src.first
theorem hSize (src:Computes s (Instance.source∘I)):N s (Instance.h∘I):=plus (exponent src) (const s 1)
theorem dSize (src:Computes s (Instance.source∘I)):N s (Instance.d∘I):=plus (exponent src) (const s 2)
theorem grab (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h) (z:(x:α)→Cell (I x).d)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val)) (zs:Fields.B s (Instance.d∘I) (fun x=>(z x).val)) (l:Lane p):
    Computes s (fun x=>[sample ((I x).witness p) (t x) (z x) l]):=by
  have y:Computes s (fun x=>List.ofFn (address (t x,z x,l))):=by
    apply (ts.append (zs.append (constant s (List.ofFn (tag p l))).computes)).congr;intro x
    simp only [address,List.ofFn_fin_append];rfl
  exact Evaluator.apply_ src.second.second y
theorem zero (src:Computes s (Instance.source∘I)):Fields.B s (Instance.d∘I) (fun _=>0):=
  Fields.unary (fun _=>Nat.two_pow_pos _) (dSize src) (const s 0)
theorem reg (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val)) (i:Fin p.D.q):
    Computes s (fun x=>[((I x).row p (t x)).reg i]):=grab p src t (fun x=>positive0 (I x).d) ts (zero src) (regL p i)
theorem seen (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val)) (i:Fin p.D.k) (b:Fin 2):
    Computes s (fun x=>[((I x).row p (t x)).seen i b]):=grab p src t (fun x=>positive0 (I x).d) ts (zero src) (readL p i b)
theorem pick (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val)):
    Computes s (fun x=>[((I x).row p (t x)).pick]):=grab p src t (fun x=>positive0 (I x).d) ts (zero src) (pickL p)
theorem cell_ (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h) (z:(x:α)→Cell (I x).d)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val)) (zs:Fields.B s (Instance.d∘I) (fun x=>(z x).val)) (i:Fin p.D.k) (b:Fin 2):
    Computes s (fun x=>[((I x).row p (t x)).tape i (z x) b]):=grab p src t z ts zs (dataL p i b)
theorem head (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val)) (i:Fin p.D.k):
    Fields.B s (Instance.d∘I) (fun x=>(((I x).row p (t x)).head i).val):=by
  let n:=Instance.d∘I;let key_:=key s (n:=n)
  let bit:=fun (x:α) (j:Fin (n x))=>sample ((I x).witness p) (t x) (ordinalBit j) (headL p i)
  have old:Computes key_ (s∘Sigma.fst):=(copy key_).computes.first
  have nxt:Computes key_ (Instance.source∘(I∘Sigma.fst)):=old.then_ (src.reindex Sigma.fst)
  have width:=dSize nxt
  have j_:Fields.B key_ (Instance.d∘(I∘Sigma.fst)) (fun j:Item n=>j.2.val):=
    Fields.unary (fun j=>j.2.isLt.trans Nat.lt_two_pow_self) width (copy key_).computes.second
  have raw:Computes key_ (fun j:Item n=>[bit j.1 j.2]):=
    grab p nxt (fun j=>t j.1) (fun j=>ordinalBit j.2) (old.then_ (ts.reindex Sigma.fst)) j_ (headL p i)
  apply (ClausePrefix.Raw.bitsFrom n bit (dSize src) raw).congr;intro x;apply congrArg List.ofFn
  apply FiniteThreshold.number_injective;exact (FiniteThreshold.number_digits _ _ (FiniteThreshold.number_lt (bit x))).symm
end Access
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.Access.head

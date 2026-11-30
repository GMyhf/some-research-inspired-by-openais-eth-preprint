import Paper7.GlobalParityGateBlocks

/-! Raw gate clauses in their original truth-table order. The public
counter attached to each gate gives its assigned variable and both
previously emitted operands. Signed literal terms remain available to
the two occurrence transformations. -/
namespace Paper7.GlobalParityClauseBlocks
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityGateBlocks GlobalParityTruthRecords GlobalParityTruthClauses
open DefinitionalCNF
inductive Sign (k:ℕ) where
  | fixed (b:Bool)
  | cell (t:Term k)
abbrev Lit (k:ℕ):=Term k×Sign k
abbrev Cl (k:ℕ):=List (Lit k)
def signValue (m:ℕ→Bool) {k:ℕ} (s:Sign k) (v:Fin k→ℕ):Bool:=match s with | .fixed b=>b | .cell t=>m (t.eval v)
def litValue (m:ℕ→Bool) {k:ℕ} (a:Lit k) (v:Fin k→ℕ):ℕ×Bool:=(a.1.eval v,signValue m a.2 v)
def clauseValue (m:ℕ→Bool) {k:ℕ} (c:Cl k) (v:Fin k→ℕ):Clause ℕ:=c.map (litValue m · v)
def moveS (f:Fin k→Fin d):Sign k→Sign d
  | .fixed b=>.fixed b
  | .cell t=>.cell (t.rename f)
def moveL (f:Fin k→Fin d) (z:Lit k):Lit d:=(z.1.rename f,moveS f z.2)
def moveC (f:Fin k→Fin d) (c:Cl k):Cl d:=c.map (moveL f)
theorem movedL (m:ℕ→Bool) (f:Fin k→Fin d) (z:Lit k) (v:Fin d→ℕ):
    litValue m (moveL f z) v=litValue m z (v∘f):=by obtain ⟨a,b⟩:=z;cases b <;>simp [litValue,moveL,moveS,signValue,Term.renamed]
theorem movedC (m:ℕ→Bool) (f:Fin k→Fin d) (z:Cl k) (v:Fin d→ℕ):
    clauseValue m (moveC f z) v=clauseValue m z (v∘f):=by simp [clauseValue,moveC,List.map_map,Function.comp_def,movedL]
def fixed (t:Term d) (b:Bool):Lit d:=(t,.fixed b)
def before (r i:Term d):Term d:=(r.minus (.constant 1)).minus i
def cases_ (l:List (Cl k)):Blocks Cl k:=l.foldr (fun c t=>.append (.one c) t) .empty
theorem cases_val (m:ℕ→Bool) (l:List (Cl k)) (v:Fin k→ℕ):
    (cases_ l).denote (clauseValue m) v=l.map (clauseValue m · v):=by
  induction l with | nil=>rfl | cons c t ih=>change _::(cases_ t).denote _ v=_::_;rw [ih]
def baseRows (N r:Term d):Inst d→Blocks Cl d
  | .input a=>cases_ [[fixed (N.plus r) false,fixed a true],[fixed (N.plus r) true,fixed a false]]
  | .constant b=>.one [fixed (N.plus r) b]
  | .bin f i j=>cases_ ([(false,false),(false,true),(true,false),(true,true)].map
      (fun b=>[fixed (N.plus (before r i)) (!b.1),fixed (N.plus (before r j)) (!b.2),fixed (N.plus r) (f b.1 b.2)]))
def key (n:ℕ):ℕ⊕ℕ→ℕ:=Sum.elim id (n+·)
theorem raw (m:ℕ→Bool) (N r:Term d) (g:Inst d) (v:Fin d→ℕ):
    (baseRows N r g).denote (clauseValue m) v=rename (key (N.eval v)) (local_ (r.eval v) (val_ g v)):=by
  cases g <;>rfl
theorem tagged (n:ℕ) (rows_:List (Row ℕ)) (base:ℕ):
    (tag (fun _=>1) base rows_).flatMap (fun x=>rename (key n) (local_ x.1 x.2))=rename (key n) (clauses base rows_):=by
  induction rows_ generalizing base with
  | nil=>rfl
  | cons g gs ih=>rw [tag,List.flatMap_cons,ih,clauses];exact List.map_append.symm
#print axioms raw
#print axioms tagged
end Paper7.GlobalParityClauseBlocks


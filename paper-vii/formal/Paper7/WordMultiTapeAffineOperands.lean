import Paper7.WordMultiTapeCounterWorkspace

/-! Load an affine expression into a local runtime register. Every
source summand is copied by the real unary copy subroutine, preserving
the permanent register values. The destination is physically cleared. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call

structure Expr (k : ℕ) where
  offset : ℕ
  terms : List (Fin k)

def Expr.value (x : Expr k) (p : Fin k→ℕ) := x.offset+(x.terms.map p).sum
def Expr.literal (v : ℕ) : Expr k:=⟨v,[]⟩
def Expr.shift (i : Fin k) (v : ℕ) : Expr k:=⟨v,[i]⟩

def addTerms (j : Fin h) : List (Fin k)→Stmt Z (k+h+1)
  | []=>.skip
  | i::is=>.seq (copyAdd (parent h i) (child k j) (scratch k h)) (addTerms j is)

def termCost (p : Fin k→ℕ) (ls : List (Fin k)) := (ls.map (fun i=>7*p i+2)).sum+1

theorem set_twice (s : Store Z h) (j : Fin h) (u v : ℕ) : (s.set j u).set j v=s.set j v := by
  ext i
  · by_cases e : i=j <;> simp [Store.set,update,e]
  · rfl

@[simp] theorem set_reg (s : Store Z h) (j : Fin h) (v : ℕ) : (s.set j v).reg j=v := by simp [Store.set,update]

theorem terms_run (p : Fin k→ℕ) (s : Store Z h) (j : Fin h) (ls : List (Fin k)) :
    Does (addTerms j ls) (pack p s) (termCost p ls) (pack p (s.set j (s.reg j+(ls.map p).sum))) := by
  induction ls generalizing s with
  | nil=>simpa [addTerms,termCost,set_self] using Does.skip (pack p s)
  | cons i ls ih=>
    let S:=s.set j (s.reg j+p i)
    have A:=copy p s i j
    have B:=ih S
    have total : 7*p i+2+termCost p ls=termCost p (i::ls):=by simp [termCost,Nat.add_assoc]
    simpa only [addTerms,total,S,set_reg,set_twice,List.map_cons,List.sum_cons,Nat.add_assoc] using Does.seq A B

def load (j : Fin h) (e : Expr k) : Stmt Z (k+h+1) :=
  .seq (clear (child k j)) (.seq (advance (child k j) e.offset) (addTerms j e.terms))

def loadCost (p : Fin k→ℕ) (before : ℕ) (e : Expr k) := 2*before+1+(e.offset+1+termCost p e.terms)

theorem loaded (p : Fin k→ℕ) (s : Store Z h) (j : Fin h) (e : Expr k) :
    Does (load j e) (pack p s) (loadCost p (s.reg j) e) (pack p (s.set j (e.value p))) := by
  have A : Does (clear (child k j)) (pack p s) (2*s.reg j+1) (pack p (s.set j 0)):=by
    simpa only [at_child,set_child] using cleared (pack p s) (child k j)
  have B : Does (advance (child k j) e.offset) (pack p (s.set j 0)) (e.offset+1) (pack p (s.set j e.offset)):=by
    simpa only [at_child,set_child,set_reg,set_twice,Nat.zero_add] using advanced (pack p (s.set j 0)) (child k j) e.offset
  have C:=terms_run p (s.set j e.offset) j e.terms
  rw [set_reg,set_twice] at C
  exact Does.seq A (Does.seq B C)

def feeBound (B : ℕ) (e : Expr k) := 2*B+e.offset+3+e.terms.length*(7*B+2)

theorem load_bound (p : Fin k→ℕ) (e : Expr k) (t B : ℕ) (limit : ∀i,p i≤B) (old : t≤B) : loadCost p t e≤feeBound B e := by
  have total (ls : List (Fin k)) : (ls.map (fun i=>7*p i+2)).sum≤ls.length*(7*B+2):=by
    induction ls with
    | nil=>simp
    | cons i ls ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.succ_mul ls.length]
      have h:=limit i
      omega
  have v:=total e.terms
  unfold loadCost feeBound termCost
  omega

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call.loaded
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call.load_bound

import Paper7.NativeHermiteRegisterOp
import Paper7.NativeFamilyGuardTemplate

/-! Unroll fixed integer-register loops as a uniform Boolean family.
Its scratch base is computed from the entire source syntax, including
all nested loop indices. The simulated integer state is exact modulo
the public bit width at every register. -/
namespace Paper7.NativeHermiteMachine
open NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def integerRun (ps:List Row) (s:ℕ→ℤ):ℕ→ℤ:=ps.foldl (fun state row=>assign row state) s

theorem appended (l r:List Row) (s:ℕ→ℤ): integerRun (l++r) s=integerRun r (integerRun l s):=List.foldl_append ..

def compile:{k:ℕ}→(F:Family k)→(w B:Term k)→Family k
  | _,.empty,_,_=>.empty
  | _,.gate x y d o,w,B=>writeT w B x y d o
  | _,.seq a b,w,B=>.seq (compile a w B) (compile b w B)
  | _,.each n a,w,B=>.each n (compile a w.up B.up)
  | _,.branch x y a b,w,B=>.branch x y (compile a w B) (compile b w B)
  | _,.local_ x a,w,B=>.local_ x (compile a w.up B.up)

theorem compiled (P:Family k) (w B:Term k) (v:Fin k→ℕ):
    (compile P w B).rows v=(P.rows v).flatMap (writeOp (w.eval v) (B.eval v)):=by
  induction P with
  | empty=>rfl
  | gate x y d o=>simpa only [compile,Family.rows,List.flatMap_singleton] using written w B x y d o v
  | seq a b ih jh=>simp only [compile,Family.rows,ih,jh,List.flatMap_append]
  | each n a ih=>simp only [compile,Family.rows,ih,Term.lifted,List.flatMap_assoc]
  | branch x y a b ih jh=>simp only [compile,Family.rows,ih,jh];split <;>rfl
  | local_ x a ih=>simp only [compile,Family.rows,ih,Term.lifted]

theorem ran (w B:ℕ) (ps:List Row) (m:ℤ→Bool) (s:ℕ→ℤ) (shape:Inside B ps) (seed:State w B m s):
    State w B (rows 0 m (ps.flatMap (writeOp w B))) (integerRun ps s):=by
  induction ps generalizing m s with
  | nil=>exact seed
  | cons r rs ih=>
    obtain ⟨x,y,d⟩:=shape r (List.mem_cons_self ..)
    have one:=executed w B r m s seed x y d
    simpa only [List.flatMap_cons,rows_append,integerRun,List.foldl_cons] using
      ih _ _ (fun t ht=>shape t (List.mem_cons_of_mem _ ht)) one

def registerCount (P:Family k) (reserve:Term k):Term k:=NativeFamilyGuard.ceiling P reserve
def lower (P:Family k) (width reserve:Term k):Family k:=compile P width (registerCount P reserve)

theorem lowered (P:Family k) (width reserve:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (s:ℕ→ℤ)
    (seed:State (width.eval v) ((registerCount P reserve).eval v) m s):
    State (width.eval v) ((registerCount P reserve).eval v)
      (rows 0 m ((lower P width reserve).rows v)) (integerRun (P.rows v) s):=by
  rw [lower,compiled];exact ran _ _ _ _ _ (NativeFamilyGuard.inside_ceiling P reserve v) seed
end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.lowered

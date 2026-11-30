import Paper7.NativeDfsRingInstruction
import Paper7.NativeFamilyGuardTemplate

/-! Each bounded source loop is lowered to the same fixed Boolean-row
template for every e, jet length and precision. All live ring cells
and every bit of the multiplication table retain their meanings. -/
namespace Paper7.NativeDfsRing
open NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter NativeFamilyGuard
open PermissionJetProductCell PermissionJetRingRegisters Polynomial
open scoped Polynomial

def runR {R:Type} [CommRing R] (e w ell:ℕ) (ps:List Row) (s:ℕ→R):ℕ→R:=ps.foldl (fun state r=>save e w ell r state) s

theorem joinR {R:Type} [CommRing R] (e w ell:ℕ) (xs ys:List Row) (s:ℕ→R):
    runR e w ell (xs++ys) s=runR e w ell ys (runR e w ell xs s):=List.foldl_append ..

def compile:{k:ℕ}→Family k→(w ell e t base B:Term k)→Family k
  | _,.empty,_,_,_,_,_,_=>.empty
  | _,.gate a b d tag,w,ell,e,t,base,B=>writeT w ell e t base B a b d tag
  | _,.seq a b,w,ell,e,t,base,B=>.seq (compile a w ell e t base B) (compile b w ell e t base B)
  | _,.each n a,w,ell,e,t,base,B=>.each n (compile a w.up ell.up e.up t.up base.up B.up)
  | _,.branch x y a b,w,ell,e,t,base,B=>.branch x y (compile a w ell e t base B) (compile b w ell e t base B)
  | _,.local_ x a,w,ell,e,t,base,B=>.local_ x (compile a w.up ell.up e.up t.up base.up B.up)

theorem compiled (P:Family k) (w ell e t base B:Term k) (v:Fin k→ℕ):
    (compile P w ell e t base B).rows v=(P.rows v).flatMap (write (w.eval v) (ell.eval v) (e.eval v) (t.eval v) (base.eval v) (B.eval v)):=by
  induction P with
  | empty=>rfl
  | gate x y d tag=>simpa only [compile,Family.rows,List.flatMap_singleton] using written w ell e t base B x y d tag v
  | seq a b ih jh=>simp only [compile,Family.rows,ih,jh,List.flatMap_append]
  | each n a ih=>simp only [compile,Family.rows,ih,Term.lifted,List.flatMap_assoc]
  | branch x y a b ih jh=>simp only [compile,Family.rows,ih,jh];split <;>rfl
  | local_ x a ih=>simp only [compile,Family.rows,ih,Term.lifted]

theorem execute (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    {w ell:ℕ} (t base B:ℕ) (ps:List Row) (s:ℕ→AlgebraWord f w ell) (m:ℤ→Bool) (shape:Inside B ps)
    (tf:t+w*((n+1)*(n+1)*(n+1))≤base) (tab:tableHolds m (n+1) t (table (n:=n) f w)) (old:State f hm deg w ell base B m s):
    let out:=rows 0 m (ps.flatMap (write w ell (n+1) t base B))
    (∀j:ℕ,j<base → out j=m j) ∧ State f hm deg w ell base B out (runR (n+1) w ell ps s):=by
  induction ps generalizing m s with
  | nil=>exact ⟨fun _ _=>rfl,old⟩
  | cons r rs ih=>
    let mid:=rows 0 m (write w ell (n+1) t base B r)
    obtain ⟨x,y,d⟩:=shape r (List.mem_cons_self ..)
    obtain ⟨same,values⟩:=instruction f hm deg t base B r s m tf tab old x y d
    have later:=ih _ mid (fun q hq=>shape q (List.mem_cons_of_mem _ hq)) (table_keep _ m mid same tf tab) values
    dsimp only;simp only [List.flatMap_cons,rows_append]
    exact ⟨fun i hi=>(later.1 i hi).trans (same i hi),later.2⟩

def lower (P:Family k) (w ell e t base reserve:Term k):Family k:=compile P w ell e t base (ceiling P reserve)

theorem lowered (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (P:Family k) (w ell e t base reserve:Term k) (v:Fin k→ℕ) (size_:e.eval v=n+1)
    (s:ℕ→AlgebraWord f (w.eval v) (ell.eval v)) (m:ℤ→Bool)
    (fit:t.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤base.eval v)
    (tab:tableHolds m (n+1) (t.eval v) (table (n:=n) f (w.eval v)))
    (seed:State f hm deg (w.eval v) (ell.eval v) (base.eval v) ((ceiling P reserve).eval v) m s):
    let out:=rows 0 m ((lower P w ell e t base reserve).rows v)
    (∀j:ℕ,j<base.eval v → out j=m j) ∧ State f hm deg (w.eval v) (ell.eval v) (base.eval v) ((ceiling P reserve).eval v)
      out (runR (n+1) (w.eval v) (ell.eval v) (P.rows v) s):=by
  rw [lower,compiled,size_];exact execute f hm deg _ _ _ _ s m (inside_ceiling P reserve v) fit tab seed
end Paper7.NativeDfsRing
#print axioms Paper7.NativeDfsRing.lowered

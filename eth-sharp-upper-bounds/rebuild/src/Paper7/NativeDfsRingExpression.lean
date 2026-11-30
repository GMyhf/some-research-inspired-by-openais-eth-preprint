import Paper7.NativeDfsRingControl

/-! A cell formula reads earlier registers and writes one complete ring
value. Its intermediate cells lie strictly after the destination, so
the next cell can reuse them. -/
namespace Paper7.NativeDfsRing
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
variable {R:Type} [CommRing R]

inductive Expr (k:ℕ) where
  | load (a:Term k)
  | binary (tag:Fin 16) (left right:Expr k)
  | branch (a b:Term k) (yes no:Expr k)

def Expr.value (e w ell:ℕ):Expr k→(Fin k→ℕ)→(ℕ→R)→R
  | .load a,v,s=>s (a.eval v)
  | .binary o a b,v,s=>op e w ell o (a.value e w ell v s) (b.value e w ell v s)
  | .branch a b x y,v,s=>if a.eval v=b.eval v then x.value e w ell v s else y.value e w ell v s

def Expr.Safe:Expr k→(Fin k→ℕ)→ℕ→Prop
  | .load a,v,d=>a.eval v<d
  | .binary _ a b,v,d=>a.Safe v d ∧ b.Safe v d
  | .branch a b x y,v,d=>if a.eval v=b.eval v then x.Safe v d else y.Safe v d

def offset (a:Term k) (j:ℕ):Term k:=a.plus (.constant j)
def Expr.code:Expr k→Term k→Family k
  | .load a,d=>.gate a (.constant 0) d 0
  | .binary o a b,d=>.seq (a.code (offset d 1)) (.seq (b.code (offset d 2)) (.gate (offset d 1) (offset d 2) d o))
  | .branch a b p q,d=>.branch a b (p.code d) (q.code d)

def Prefix (a:ℕ) (state ref_:ℕ→R):Prop:=∀i<a,state i=ref_ i

theorem eval_gate (e w ell a b d:ℕ) (s:ℕ→R) (tag:Fin 16):
    let y:=runR e w ell [⟨a,b,d,tag⟩] s
    Prefix d y s ∧ y d=op e w ell tag (s a) (s b):=by
  exact ⟨fun i hi=>if_neg hi.ne,if_pos rfl⟩

theorem Expr.computed (p:Expr k) (e w ell:ℕ) (d:Term k) (v:Fin k→ℕ) (s ref_:ℕ→R) (B:ℕ)
    (zero:ref_ 0=0) (pos:0<B) (fit:B≤d.eval v) (safe:p.Safe v B) (seed:Prefix B s ref_):
    let out:=runR e w ell ((p.code d).rows v) s
    Prefix (d.eval v) out s ∧ out (d.eval v)=p.value e w ell v ref_:=by
  induction p generalizing d s with
  | load a=>
    have one:=eval_gate e w ell (a.eval v) 0 (d.eval v) s 0
    apply And.intro one.1;apply one.2.trans
    change s (a.eval v)+s 0=ref_ (a.eval v)
    rw [seed _ safe,seed 0 pos,zero,add_zero]
  | binary tag a b ia ib=>
    let D:=d.eval v;let u:=runR e w ell ((a.code (offset d 1)).rows v) s
    let t:=runR e w ell ((b.code (offset d 2)).rows v) u
    have first_:=ia (offset d 1) s (by change B≤D+1;omega) safe.1 seed
    have same:Prefix B u ref_:=fun i hi=>(first_.1 i (by change i<D+1;omega)).trans (seed i hi)
    have second_:=ib (offset d 2) u (by change B≤D+2;omega) safe.2 same
    have x:t (D+1)=a.value e w ell v ref_:=(second_.1 _ (by change D+1<D+2;omega)).trans first_.2
    have y:t (D+2)=b.value e w ell v ref_:=second_.2
    have last_:=eval_gate e w ell (D+1) (D+2) D t tag
    simp only [code,Family.rows,joinR]
    exact ⟨fun i hi=>(last_.1 i hi).trans ((second_.1 i (by change i<D+2;omega)).trans (first_.1 i (by change i<D+1;omega))),
      last_.2.trans (congrArg₂ (op e w ell tag) x y)⟩
  | branch a b x y ih jh=>
    dsimp only [code,Family.rows,value,Safe] at safe ⊢
    split <;>simp_all

theorem consecutive (e w ell K start stride:ℕ) (body:ℕ→List Row) (s ref_:ℕ→R) (initial:Prefix start s ref_)
    (step:∀i<K,∀z:ℕ→R,Prefix (start+stride*i) z ref_→Prefix (start+stride*(i+1)) (runR e w ell (body i) z) ref_):
    Prefix (start+stride*K) (runR e w ell ((List.range K).flatMap body) s) ref_:=by
  induction K with
  | zero=>simpa only [Nat.mul_zero,Nat.add_zero,List.range_zero,List.flatMap_nil] using initial
  | succ k ih=>
    have prior:=ih (fun i hi=>step i (by omega))
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,joinR]
    exact step k (Nat.lt_succ_self _) _ prior

theorem Expr.next (p:Expr k) (e w ell:ℕ) (d:Term k) (v:Fin k→ℕ) (s ref_:ℕ→R)
    (zero:ref_ 0=0) (pos:0<d.eval v) (safe:p.Safe v (d.eval v)) (seed:Prefix (d.eval v) s ref_)
    (val_:p.value e w ell v ref_=ref_ (d.eval v)):
    Prefix (d.eval v+1) (runR e w ell ((p.code d).rows v) s) ref_:=by
  have out:=p.computed e w ell d v s ref_ _ zero pos le_rfl safe seed
  intro i hi;rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hj | rfl
  · exact (out.1 i hj).trans (seed i hj)
  · exact out.2.trans val_
end Paper7.NativeDfsRing
#print axioms Paper7.NativeDfsRing.Expr.next

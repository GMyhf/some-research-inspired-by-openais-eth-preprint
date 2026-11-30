import Paper7.PermissionBareTupleFields

/-! Arithmetic on the original physical record table may read RAM
and search for intermediate coordinates. A field has a finite public
search bound and a Boolean graph on the original, protected prefix.
Composition searches and verifies all its argument values before
applying the next instruction. -/
namespace Paper7.PermissionBarePhysicalField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation
structure Field (k:ℕ) where
  limit:Term k
  test:Rel (k+1)

def Exact (f:Field k) (v:Fin k→ℕ) (m:ℤ→Bool) (a x:ℕ):Prop:=
  x<f.limit.eval v ∧ ∀y,f.test.holds (extend v y) m a ↔ y=x

def input (t:Term k):Field k:=⟨t.plus (.constant 1),.pure_ (.eq index t.up)⟩
theorem entered (t:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (a:ℕ):Exact (input t) v m a (t.eval v):=by
  refine ⟨Nat.lt_succ_self _,?_⟩;intro y
  change index.eval (extend v y)=t.up.eval (extend v y) ↔ _
  rw [index_value,Term.lifted]

def addLimits (args:Fin n→Field k):Term k:=(List.finRange n).foldr (fun i b=>(args i).limit.plus b) (.constant 1)
theorem within (args:Fin n→Field k) (v:Fin k→ℕ) (i:Fin n):(args i).limit.eval v≤(addLimits args).eval v:=by
  let total:=fun (l:List (Fin n))=>l.foldr (fun j (b:Term k)=>(args j).limit.plus b) (.constant 1)
  suffices ∀l:List (Fin n),i∈l→(args i).limit.eval v≤(total l).eval v from this _ (List.mem_finRange i)
  intro l;induction l with
  | nil=>simp
  | cons j l ih=>
    intro h;change _≤(args j).limit.eval v+(total l).eval v
    rcases List.mem_cons.mp h with rfl|hi
    · omega
    · exact (ih hi).trans (Nat.le_add_left ..)

def all_ (l:List (Rel k)):Rel k:=l.foldr Rel.and (.pure_ (.eq (.constant 0) (.constant 0)))
theorem listed (l:List (Rel k)) (v:Fin k→ℕ) (m:ℤ→Bool) (a:ℕ):
    (all_ l).holds v m a ↔ ∀p∈l,p.holds v m a:=by
  induction l with
  | nil=>simp [all_,Rel.holds,Test.holds]
  | cons p l ih=>change (p.holds v m a∧(all_ l).holds v m a)↔_;rw [ih];simp

def bindArgs (k n:ℕ) (i:Fin n):Fin (k+1)→Term (k+1+n):=
  Fin.lastCases (variable_ (k+1) n i) (fun j=>shift ((Term.var j).up) n)

theorem boundArgs (v:Fin k→ℕ) (y:ℕ) (t:Tuple n) (i:Fin n):
    Family.Window.args (bindArgs k n i) (env (extend v y) t)=extend v (value t i):=by
  funext j;refine Fin.lastCases ?_ (fun p=>?_) j
  · simp only [Family.Window.args,bindArgs,Fin.lastCases_last,variable_ok,extend]
  · simp only [Family.Window.args,bindArgs,Fin.lastCases_castSucc,PermissionBareRecordRelation.shifted,Term.lifted,Term.eval,extend]

def tests (fs:Fin n→Field k):Rel (k+1+n):=
  all_ ((List.finRange n).map (fun i=>(fs i).test.pull (bindArgs k n i)))
theorem arguments (fs:Fin n→Field k) (v:Fin k→ℕ) (m:ℤ→Bool) (a y:ℕ) (t:Tuple n) (xs:Fin n→ℕ)
    (ok:∀i,Exact (fs i) v m a (xs i)):
    (tests fs).holds (env (extend v y) t) m a ↔ value t=xs:=by
  simp only [tests,listed,List.forall_mem_map,List.mem_finRange,forall_const,Rel.pulled,boundArgs]
  exact ⟨fun h=>funext (fun i=>(ok i).2 _ |>.mp (h i)),fun h i=>(ok i).2 _ |>.mpr (congrFun h i)⟩

abbrev Instruction (n:ℕ):=∀{s:ℕ},(Fin n→Term s)→Term s→Rel s
def execute (fs:Fin n→Field k) (limit:Term k) (op:Instruction n):Field k:=
  ⟨limit,many (addLimits fs).up n (.and (tests fs)
    (op (variable_ (k+1) n) (shift (index (k:=k)) n)))⟩

theorem executed (fs:Fin n→Field k) (limit:Term k) (op:Instruction n) (v:Fin k→ℕ) (m:ℤ→Bool) (a:ℕ)
    (xs:Fin n→ℕ) (x:ℕ) (ok:∀i,Exact (fs i) v m a (xs i)) (bound:x<limit.eval v)
    (does_:∀{s} (u:Fin n→Term s) (dst:Term s) (e:Fin s→ℕ), (∀i,(u i).eval e=xs i)→
      ((op u dst).holds e m a ↔ dst.eval e=x)):
    Exact (execute fs limit op) v m a x:=by
  refine ⟨bound,?_⟩;intro y;rw [execute,many_ok]
  have hit (t:Tuple n) (h:value t=xs):
      (op (variable_ (k+1) n) (shift (index (k:=k)) n)).holds (env (extend v y) t) m a ↔ y=x:=by
    apply Iff.trans (does_ (variable_ (k+1) n) _ (env (extend v y) t) (fun i=>(variable_ok ..).trans (congrFun h i)))
    rw [PermissionBareRecordRelation.shifted,index_value]
  constructor
  · rintro ⟨t,_,vals,yes⟩;exact (hit t ((arguments fs v m a y t xs ok).mp vals)).mp yes
  · intro at_;let t:=ofFn_ xs;have values:value t=xs:=values_of _
    refine ⟨t,(bound_iff ..).mpr ?_,(arguments fs v m a y t xs ok).mpr values,(hit t values).mpr at_⟩
    intro i;rw [values,Term.lifted];exact (ok i).1.trans_le (within fs v i)

end Paper7.PermissionBarePhysicalField
#print axioms Paper7.PermissionBarePhysicalField.executed

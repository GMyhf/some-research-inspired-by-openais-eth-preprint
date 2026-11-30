import Paper7.CircuitLanguageExplicitStack

namespace Paper7.CircuitLanguages.Preparation.ExplicitStack
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree ResidueVerdict

def stash (m : ℤ→Bool) (b : ℕ) : List Bool→(ℤ→Bool)
  | []=>m
  | x::xs=>stash (write m b x) (b+1) xs

theorem old (m : ℤ→Bool) (b : ℕ) (xs : List Bool):agree b (stash m b xs) m:=by
  intro i lo;induction xs generalizing m b with
  | nil=>rfl
  | cons x xs ih=>exact (ih (write m b x) (b+1) (by omega)).trans (earlier m b i x lo)

theorem stored (m : ℤ→Bool) (b : ℕ) (xs : List Bool) (i : Fin xs.length):stash m b xs (b+i.val:ℕ)=xs.get i:=by
  induction xs generalizing m b with
  | nil=>exact i.elim0
  | cons x xs ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · change stash (write m b x) (b+1) xs (b+0:ℕ)=x
      exact (old (write m b x) (b+1) xs b (Nat.lt_succ_self b)).trans (at_cell m b x)
    · change stash (write m b x) (b+1) xs (b+(j.val+1):ℕ)=xs.get j
      rw [show b+(j.val+1)=b+1+j.val by omega];exact ih _ _ j

theorem snoc (m : ℤ→Bool) (b : ℕ) (xs : List Bool) (x : Bool):
    stash m b (xs++[x])=write (stash m b xs) (b+xs.length) x:=by
  induction xs generalizing m b with
  | nil=>rfl
  | cons y ys ih=>
    change stash (write m b y) (b+1) (ys++[x])=_
    rw [ih];congr 1;change b+1+ys.length=b+(ys.length+1);omega

theorem stable (t : Test k) (b : Term k) (v : Fin k→ℕ) (m p : ℤ→Bool)
    (safe : t.safe v (b.eval v)) (same : agree (b.eval v) p m) : t.value v p=t.value v m:=
  ((t.actual b v p safe p (fun _ _=>rfl)).1).symm.trans ((t.actual b v m safe p same).1)

theorem number_stable (a w b : ℕ) (p m : ℤ→Bool) (same : agree b p m) (limit : a+w≤b) :
    ExplicitAddress.numeric p a w=ExplicitAddress.numeric m a w:=by
  apply congrArg FiniteThreshold.number;funext i;apply same;have:=i.isLt;omega

end Paper7.CircuitLanguages.Preparation.ExplicitStack
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitStack.stored


import Paper7.NativeFieldChoice
import Paper7.CircuitLanguageResidueSlices

/-! A source-computed one-hot bit bank selects a numerical loop
parameter, even when the chosen continuation overwrites its input.
The flags and the actual guarded computation have disjoint addresses. -/
namespace Paper7.NativeOneHotParameter
open NativeBinary NativeFamilyGuard WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter BooleanTree
open CircuitLanguages.Preparation.ResidueSlices

def guarded (F:Family k) (flag cap:Term k):Family k:=
  .seq (gateTemplate flag flag cap (fun x _=>x)) (bodyT F cap)
theorem guarded_run (F:Family k) (f c:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (inside:Inside (c.eval v) (F.rows v)) (j:ℕ) (hj:j<c.eval v):
    rows 0 m ((guarded F f c).rows v) j=if m (f.eval v) then rows 0 m (F.rows v) j else m j:=by
  change rows 0 m (_++_) j=_
  rw [body_printed];exact NativeFamilyGuard.value _ _ _ _ inside _ hj

def flagBase (F:Family (k+1)) (n keep:Term k):=NativeFieldChoice.addressLimit F n keep
def limit (F:Family (k+1)) (n keep:Term k):=(flagBase F n keep).plus n
def atIndex (F:Family (k+1)) (n keep:Term k):Family (k+1):=
  guarded F ((flagBase F n keep).up.plus (index k)) (limit F n keep).up
def loop (F:Family (k+1)) (n keep:Term k):Family k:=.each n (atIndex F n keep)

theorem before_choice (F:Family (k+1)) (n keep:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:ℕ) (chosen:x<n.eval v)
    (flags:∀u<n.eval v,m ((flagBase F n keep).eval v+u:ℕ)=decide (u=x)) (count:ℕ) (small:count≤n.eval v):
    let work:=(List.range count).flatMap (fun u=>(atIndex F n keep).rows (extend v u))
    ∀j:ℕ,j<(limit F n keep).eval v → rows 0 m work j=if x<count then rows 0 m (F.rows (extend v x)) j else m j:=by
  let a:=(flagBase F n keep).eval v;let c:=(limit F n keep).eval v
  have total:c=a+n.eval v:=rfl
  have inside (u:ℕ) (hu:u<n.eval v):Inside a (F.rows (extend v u)):=NativeFieldChoice.bounded F n keep v u hu
  induction count with
  | zero=>dsimp only;intro j _;simp only [List.range_zero,List.flatMap_nil,rows,Nat.not_lt_zero,if_false]
  | succ t ih=>
    let work:=(List.range t).flatMap (fun i=>(atIndex F n keep).rows (extend v i))
    let now:=rows 0 m work
    have old:∀j:ℕ,j<c→now j=if x<t then rows 0 m (F.rows (extend v x)) j else m j:=ih (by omega)
    have ht:t<n.eval v:=by omega
    have ht':a+t<c:=by omega
    have flag:now (a+t:ℕ)=decide (t=x):=by
      rw [old _ ht'];split
      · exact (NativeFamilyMemory.after a _ m (inside x chosen) _ (by omega)).trans (flags t ht)
      · exact flags t ht
    dsimp only
    intro j hj
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    change rows 0 now ((atIndex F n keep).rows (extend v t)) j=_
    have step:=guarded_run F ((flagBase F n keep).up.plus (index k)) (limit F n keep).up (extend v t) now
      (NativeFamilyMemory.weaken (inside t ht) (by rw [Term.lifted];change a≤c;omega)) j
      (by rwa [Term.lifted])
    simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index,extend,Fin.lastCases_last] at step
    change rows 0 now ((atIndex F n keep).rows (extend v t)) j=(if now (a+t:ℕ) then _ else _) at step
    rw [step,flag]
    by_cases eq:t=x
    · subst t
      rw [if_pos (by simp),if_pos (by omega)]
      exact NativeFamilyMemory.congr_below c _ now m
        (NativeFamilyMemory.weaken (inside x chosen) (by omega))
        (fun i hi=>(old i hi).trans (if_neg (by omega))) j hj
    · rw [if_neg (by simpa using eq),old j hj]
      by_cases seen:x<t
      · rw [if_pos seen,if_pos (by omega)]
      · rw [if_neg seen,if_neg (by omega)]

def code (F:Family (k+1)) (n keep:Term k) (test:Formula (k+1)):Family k:=
  .seq (paint n (flagBase F n keep) test) (loop F n keep)
theorem chosen (F:Family (k+1)) (n keep:Term k) (test:Formula (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool)
    (x:ℕ) (hx:x<n.eval v)
    (safe:∀u<n.eval v,test.safe (extend v u) ((flagBase F n keep).eval v))
    (match_:∀u<n.eval v,test.value (extend v u) m=decide (u=x)):
    ∀j:ℕ,j<(flagBase F n keep).eval v → rows 0 m ((code F n keep test).rows v) j=rows 0 m (F.rows (extend v x)) j:=by
  let K:=(flagBase F n keep).eval v
  let a:=rows 0 m ((paint n (flagBase F n keep) test).rows v)
  obtain ⟨hits,same⟩:=painted n (flagBase F n keep) test v m safe
  have flags (u:ℕ) (hu:u<n.eval v):a (K+u:ℕ)=decide (u=x):=(hits ⟨u,hu⟩).trans (match_ u hu)
  intro j hj
  have p:=before_choice F n keep v a x hx flags (n.eval v) le_rfl j (by change j<K+n.eval v;omega)
  rw [if_pos hx] at p
  simp only [code,Family.rows,rows_append];exact p.trans
    (NativeFamilyMemory.congr_below K _ a m (NativeFieldChoice.bounded F n keep v x hx) same j hj)

end Paper7.NativeOneHotParameter
#print axioms Paper7.NativeOneHotParameter.chosen

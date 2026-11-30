import Paper7.WordMultiTapeBinaryLoader

namespace Paper7.WordSimulation.MultiTape.BinaryLoader

theorem eval_add (xs : List Bool) (s : State) (n m : ℕ) :
    eval xs s (n+m)=eval xs (eval xs s n) m := by
  induction m with
  | zero=>rfl
  | succ m ih=>simpa only [Nat.add_succ,eval] using congrArg (tick xs) ih

theorem eval_front (xs : List Bool) (s : State) (n : ℕ) :
    eval xs s (n+1)=eval xs (tick xs s) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simpa only [eval] using congrArg (tick xs) ih

theorem doubling (xs : List Bool) (b : Bool) (p n t : ℕ) :
    eval xs ⟨.down b,p,n,t⟩ (2*n)=⟨.down b,p,0,t+2*n⟩ := by
  induction n generalizing t with
  | zero=>simp [eval]
  | succ n ih=>
    have first:eval xs ⟨.down b,p,n+1,t⟩ 2=⟨.down b,p,n,t+2⟩:=by
      simp [eval,tick,Nat.add_assoc]
    rw [show 2*(n+1)=2+2*n by omega,eval_add,first,ih]
    congr 1
    omega

theorem restoring (xs : List Bool) (b : Bool) (p n t : ℕ) :
    eval xs ⟨.restore b,p,n,t⟩ t=⟨.restore b,p,n+t,0⟩ := by
  induction t generalizing n with
  | zero=>simp [eval]
  | succ t ih=>
    rw [eval_front]
    simp only [tick,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    rw [ih]
    congr 1
    omega

theorem one_bit (xs : List Bool) (b : Bool) (p n : ℕ) (hit : xs[p]?=some b) :
    eval xs ⟨.read,p,n,0⟩ (4*n+3)=⟨.read,p+1,2*n+b.toNat,0⟩ := by
  have first:eval xs ⟨.read,p,n,0⟩ 1=⟨.down b,p,n,0⟩:=by simp [eval,tick,hit]
  have turn:eval xs ⟨.down b,p,0,2*n⟩ 1=⟨.restore b,p,0,2*n⟩:=by simp [eval,tick]
  have last:eval xs ⟨.restore b,p,2*n,0⟩ 1=⟨.read,p+1,2*n+b.toNat,0⟩:=by simp [eval,tick]
  rw [show 4*n+3=1+2*n+1+2*n+1 by omega,eval_add,eval_add,eval_add,eval_add,
    first,doubling,Nat.zero_add,turn,restoring,Nat.zero_add,last]

def value : List Bool→ℕ→ℕ
  | [],n=>n
  | b::bs,n=>value bs (2*n+b.toNat)

def work : List Bool→ℕ→ℕ
  | [],_=>0
  | b::bs,n=>4*n+3+work bs (2*n+b.toNat)

theorem process (front xs : List Bool) (n : ℕ) :
    eval (front++xs) ⟨.read,front.length,n,0⟩ (work xs n)=
      ⟨.read,(front++xs).length,value xs n,0⟩ := by
  induction xs generalizing front n with
  | nil=>simp [work,value,eval]
  | cons b bs ih=>
    have hit:(front++b::bs)[front.length]?=some b:=by simp
    rw [work,eval_add,one_bit _ b front.length n hit]
    have next:=ih (front++[b]) (2*n+b.toNat)
    simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
      value] using next

theorem value_ge (xs : List Bool) (n : ℕ) : n≤value xs n := by
  induction xs generalizing n with
  | nil=>rfl
  | cons b bs ih=>exact (by omega : n≤2*n+b.toNat).trans (ih _)

theorem work_bound (xs : List Bool) (n : ℕ) : work xs n≤xs.length*(4*value xs n+3) := by
  induction xs generalizing n with
  | nil=>simp [work]
  | cons b bs ih=>
    have tail:=ih (2*n+b.toNat)
    have mono:=value_ge (b::bs) n
    simp only [work,value,List.length_cons] at *
    nlinarith

theorem loaded (xs : List Bool) :
    let initial:=config xs ⟨.read,0,0,0⟩
    let final:=config xs ⟨.read,xs.length,value xs 0,0⟩
    run machine initial (work xs 0)=final ∧
      machine.table[code (read final)]=none ∧
      work xs 0≤xs.length*(4*value xs 0+3) := by
  dsimp only
  refine ⟨?_,?_,work_bound xs 0⟩
  · rw [run_exact]
    have h:=process [] xs 0
    simpa only [List.nil_append,List.length_nil] using congrArg (config xs) h
  · apply Cursors.inactive driver stop (tapes xs)
    simpa using reads_stop xs ⟨.read,xs.length,value xs 0,0⟩

#print axioms one_bit
#print axioms loaded
end Paper7.WordSimulation.MultiTape.BinaryLoader

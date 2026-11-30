import Paper7.WordMemorySortCircuit

/-! An exchange has its two original wire addresses. A reversal is the
wire permutation made by the right half of a Batcher block. Flattening
the original network retains its original left-to-right traversal. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace

inductive Event where
  | exchange (left right : ℕ)
  | reverse (first length : ℕ)
  deriving DecidableEq, Repr

def cross (base half : ℕ):= (List.range half).map (fun j=>Event.exchange (base+j) (base+half+j))
def trace : {k : ℕ}→Net k→ℕ→List Event
  | _,.id,_=>[]
  | _,.seq a b,x=>trace a x++trace b x
  | _,.half (k:=k) a b,x=>trace a x++trace b (x+slots k)
  | _,.cross k,x=>cross x (slots k)
  | _,.reverseRight k,x=>[.reverse (x+slots k) (slots k)]

def Event.apply [LinearOrder α] (op : Event) (x : ℕ→α) (i : ℕ):α:=match op with
  | .exchange a b=>if i=a then min (x a) (x b) else if i=b then max (x a) (x b) else x i
  | .reverse a h=>if a≤i ∧ i<a+h then x (a+(h-1-(i-a))) else x i

def execute [LinearOrder α] (xs : List Event) (x : ℕ→α):=xs.foldl (fun s o=>o.apply s) x

theorem append_run [LinearOrder α] (a b : List Event) (x : ℕ→α):execute (a++b) x=execute b (execute a x):=List.foldl_append
def partialCross (base half n : ℕ):=(List.range n).map (fun j=>Event.exchange (base+j) (base+half+j))

theorem pair_values [LinearOrder α] (base h n : ℕ) (fit:n≤h) (x : ℕ→α):
    let y:=execute (partialCross base h n) x
    (∀i<n,y (base+i)=min (x (base+i)) (x (base+h+i)) ∧ y (base+h+i)=max (x (base+i)) (x (base+h+i))) ∧
    ∀z,(z<base ∨ base+n≤z)→(z<base+h ∨ base+h+n≤z)→y z=x z:=by
  induction n with
  | zero=>exact ⟨by simp,fun _ _ _=>rfl⟩
  | succ n ih=>
    obtain ⟨values,kept⟩:=ih (Nat.le_of_succ_le fit)
    let prev:=execute (partialCross base h n) x
    let a:=base+n;let b:=base+h+n
    have freshA:prev a=x a:=kept _ (Or.inr le_rfl) (Or.inl (by dsimp [a];omega))
    have freshB:prev b=x b:=kept _ (Or.inr (by dsimp [b];omega)) (Or.inr le_rfl)
    have step:execute (partialCross base h (n+1)) x=(Event.exchange a b).apply prev:=by
      rw [partialCross,List.range_succ,List.map_append,append_run];rfl
    rw [step]
    constructor
    · intro i hi
      by_cases last:i=n
      · subst i;change (Event.exchange a b).apply prev a=min (x a) (x b) ∧ (Event.exchange a b).apply prev b=max (x a) (x b)
        simp only [Event.apply,if_true,if_neg (show b≠a by dsimp [a,b];omega),freshA,freshB,and_self]
      · obtain ⟨lo,high⟩:=values i (by omega)
        simp only [Event.apply,if_neg (show base+i≠a by dsimp [a];omega),if_neg (show base+i≠b by dsimp [b];omega),
          if_neg (show base+h+i≠a by dsimp [a];omega),if_neg (show base+h+i≠b by dsimp [b];omega)]
        exact ⟨lo,high⟩
    · intro z za zb
      rw [Event.apply,if_neg (show z≠a by dsimp [a];omega),if_neg (show z≠b by dsimp [b];omega)]
      exact kept _ (by omega) (by omega)

def comparisons : List Event→ℕ
  | []=>0 | .reverse _ _::r=>comparisons r | .exchange _ _::r=>1+comparisons r

theorem counts_append (xs ys : List Event):comparisons (xs++ys)=comparisons xs+comparisons ys:=by
  induction xs with | nil=>simp [comparisons] | cons x xs ih=>cases x <;> simp [comparisons,ih,Nat.add_assoc]
theorem counts_cross (b h : ℕ):comparisons (cross b h)=h:=by
  have all_ (n : ℕ):comparisons (partialCross b h n)=n:=by
    induction n with | zero=>rfl | succ n ih=>rw [partialCross,List.range_succ,List.map_append,counts_append];change comparisons (partialCross b h n)+1=n+1;rw [ih]
  exact all_ h

theorem counts {k : ℕ} (N : Net k) (b : ℕ):comparisons (trace N b)=N.comparators:=by
  induction N generalizing b with
  | id | reverseRight=>rfl
  | cross _=>exact counts_cross ..
  | seq a c p q | half a c p q=>simp only [trace,counts_append,p,q,Net.comparators]

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.pair_values
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.counts

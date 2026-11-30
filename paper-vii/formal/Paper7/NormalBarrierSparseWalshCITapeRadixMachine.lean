import Paper7.NormalBarrierSparseWalshCITapeRadixOrder
import Paper7.NormalBarrierSparseWalshCITapeRadixPass

/-! One fixed ordinary four-tape machine carries out the whole stable
radix sort. The fourth tape holds the unary width. At the same halt,
all data heads are home, two banks contain exactly the sorted records,
and the scratch bank is blank. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeRadix.Native
open WordSimulation.MultiTape QuotientRecovery.WalshTape

def medium (xs : List Record_) := Files.dup (tokens (file xs))
def sorter := Repeat.device reusable
def sortFrame (xs : List Record_) (j k : ℕ) :=
  Repeat.frame false (Files.media (medium xs) reusable.entry_) j (Repeat.tickets k)

theorem shift_passes (xs : List Record_) (n : ℕ) : passes (pass xs) n=passes xs (n+1) := by
  induction n with | zero=>rfl | succ n ih=>exact congrArg pass ih

theorem scheduled (K n : ℕ) (xs : List Record_) (uniform : ∀r∈xs,r.1.length=K) (fits : n≤K) :
    Repeat.Chain reusable (9*(file xs).length+14) n (medium xs) (medium (passes xs n)) := by
  induction n generalizing xs with
  | zero=>exact .nil _
  | succ n ih=>
    have nonempty (r : Record_) (h:r∈xs) : r.1≠[] := by
      intro e;have len:=uniform r h;rw [e] at len;simp at len;omega
    have rest:=ih (pass xs) (pass_uniform xs K uniform) (by omega)
    rw [pass_size,shift_passes] at rest
    exact .cons (restored xs nonempty) rest

theorem executed (K : ℕ) (xs : List Record_) (uniform : ∀r∈xs,r.1.length=K) :
    ∃ t≤K*(9*(file xs).length+16),
      run sorter (sortFrame xs 0 K) t=sortFrame (order xs K) K K ∧
      Repeat.fetch sorter (run sorter (sortFrame xs 0 K) t)=none := by
  have plan:=scheduled K K xs uniform le_rfl
  obtain ⟨t,fee,path⟩:=Repeat.proceed plan 0 K (by omega)
  rw [zero_add,sorted K xs uniform] at path
  change run sorter (sortFrame xs 0 K) t=sortFrame (order xs K) K K at path
  refine ⟨t,by simpa [Nat.add_assoc] using fee,path,?_⟩
  rw [path,sorter,sortFrame,Repeat.command]
  simp [Repeat.dispatch,Repeat.tickets]

theorem physical (K : ℕ) (xs : List Record_) (uniform : ∀r∈xs,r.1.length=K) :
    ∃ (t : ℕ) (ys : List Record_), t≤K*(9*(file xs).length+16) ∧
      run sorter (sortFrame xs 0 K) t=sortFrame ys K K ∧
      Repeat.fetch sorter (run sorter (sortFrame xs 0 K) t)=none ∧
      ys.Perm xs ∧ ys.Pairwise (fun a b=>rank K a≤rank K b) ∧
      ∀key:List Bool,ys.filter (fun r=>r.1==key)=xs.filter (fun r=>r.1==key) := by
  obtain ⟨t,fee,actual,stop⟩:=executed K xs uniform
  exact ⟨t,order xs K,fee,actual,stop,order_perm xs K,ordered xs K,fun key=>same_key_order xs key K⟩

end Paper7.NormalBarrier.SparseWalshCI.TapeRadix.Native
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeRadix.Native.physical


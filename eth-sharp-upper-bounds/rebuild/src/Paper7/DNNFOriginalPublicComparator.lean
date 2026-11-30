import Paper7.DNNFOriginalSparseCell
import Paper7.WordMultiTapeCounterRows
import Paper7.WordSimulationEncoding

/-! A uniform numeric implementation of the unsigned comparison in an
original sparse-name cell. The two input fields are consecutive bits in
the original file. Four actual Boolean RAM rows compare each new pair;
three writable cells above both fields suffice. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

def gate (x y d : ℕ) (f : Bool→Bool→Bool) : Row := ⟨x,y,d,Flat.mask f⟩

def cell (x y t : ℕ) : List Row :=
  [gate x y (t+1) (· == ·),gate x y (t+2) (fun a b=>!a && b),gate t (t+1) t (· && ·),gate t (t+2) t (· || ·)]

def combining (lower a b : Bool) := (lower && (a==b)) || (!a && b)

theorem cell_value (m : ℤ→Bool) (x y t : ℕ) (hx : x<t) (hy : y<t) :
    rows 0 m (cell x y t) t=combining (m t) (m x) (m y) := by
  have x1 : (x:ℤ)≠(t:ℤ)+1:=by omega
  have y1 : (y:ℤ)≠(t:ℤ)+1:=by omega
  simp [cell,gate,rows,writeRow,Function.update_apply,Flat.mask_value,combining,x1,y1]

def program (x y t : ℕ) : ℕ→List Row
  | 0=>[gate t t t (fun _ _=>false)]
  | n+1=>program x y t n++cell (x+n) (y+n) t

theorem above (x y t n : ℕ) : Flat.Above t (program x y t n) := by
  induction n with
  | zero=>intro r hr;simp only [program,List.mem_singleton] at hr;subst r;exact le_rfl
  | succ n ih=>
    intro r hr
    rcases List.mem_append.mp hr with earlier|here
    · exact ih r earlier
    · simp only [cell,List.mem_cons,List.not_mem_nil,or_false] at here
      rcases here with rfl|rfl|rfl|rfl <;> simp [gate]

def value (f : ℕ→Bool) : ℕ→ℕ
  | 0=>0
  | n+1=>value f n+if f n then 2^n else 0

theorem smaller (f : ℕ→Bool) (n : ℕ) : value f n<2^n := by
  induction n with
  | zero=>simp [value]
  | succ n ih=>rw [value,Nat.pow_succ];split <;> omega

theorem update_value (f g : ℕ→Bool) (n : ℕ) :
    combining (decide (value f n<value g n)) (f n) (g n)=decide (value f (n+1)<value g (n+1)) := by
  have f' :=smaller f n
  have g' :=smaller g n
  cases hx:f n <;> cases hy:g n <;> simp [combining,value,hx,hy] <;> omega

theorem computes (m : ℤ→Bool) (x y t n : ℕ) (hx : x+n≤t) (hy : y+n≤t) :
    rows 0 m (program x y t n) t=decide (value (fun j=>m (x+j:ℕ)) n<value (fun j=>m (y+j:ℕ)) n) := by
  induction n with
  | zero=>simp [program,gate,rows,writeRow,Function.update_apply,Flat.mask_value,value]
  | succ n ih=>
    have ltX : x+n<t:=by omega
    have ltY : y+n<t:=by omega
    have X:=Flat.unchanged m t (program x y t n) (above x y t n) (x+n) ltX
    have Y:=Flat.unchanged m t (program x y t n) (above x y t n) (y+n) ltY
    rw [program,Flat.rows_append,cell_value _ _ _ _ ltX ltY,ih (by omega) (by omega),X,Y]
    exact update_value _ _ n

theorem split_value (f : ℕ→Bool) (n : ℕ) :
    value f (n+1)=2*value (fun j=>f (j+1)) n+(f 0).toNat := by
  induction n with
  | zero=>cases h : f 0 <;> simp [value,h]
  | succ n ih=>
    change value f (n+1)+(if f (n+1) then 2^(n+1) else 0)=2*(value (fun j=>f (j+1)) n+(if f (n+1) then 2^n else 0))+(f 0).toNat
    rw [ih,Nat.pow_succ]
    cases f (n+1) <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero]
    omega

theorem word (f : ℕ→Bool) (n : ℕ) : value f n=(bitWord (fun i : Fin n=>f i.val)).toNat := by
  induction n generalizing f with
  | zero=>
    have h:=(bitWord (fun i : Fin 0=>f i.val)).isLt
    simp only [pow_zero] at h
    exact (Nat.eq_zero_of_le_zero (by omega : (bitWord (fun i : Fin 0=>f i.val)).toNat≤0)).symm
  | succ n ih=>
    rw [split_value,ih,Encoding.bitWord_cons_value]
    exact congrArg (fun r=>r+(f 0).toNat) (Nat.mul_comm 2 _)

theorem source_comparison (m : ℤ→Bool) (x y t a : ℕ) (hx : x+a≤t) (hy : y+a≤t)
    (v : PairPort a→Bool) (left : ∀j : Fin a,v (.inl (.bit j))=m (x+j.val:ℕ)) (right : ∀j : Fin a,v (.inr (.bit j))=m (y+j.val:ℕ)) :
    rows 0 m (program x y t a) t=(rawLess a false).run v () := by
  rw [computes m x y t a hx hy,word,word]
  unfold rawLess
  rw [Extra.compare_correct,BitVec.ult_eq_decide]
  change decide ((bitWord (fun j : Fin a=>m (x+j.val:ℕ))).toNat<(bitWord (fun j : Fin a=>m (y+j.val:ℕ))).toNat)=
    decide ((bitWord (fun j : Fin a=>v (.inl (.bit j)))).toNat<(bitWord (fun j : Fin a=>v (.inr (.bit j)))).toNat)
  rw [funext left,funext right]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare.source_comparison

import Paper7.RegionTableAddress

namespace Paper7.RegionHierarchy.Tables
abbrev Memory:=List Bool→Bool

/-- One ordinary bit-addressed RAM instruction handles one bit. The full
address is written and presented to the memory, with a charge per digit. -/
def price (key:List Bool):ℕ:=2*key.length+1
def put (m:Memory) (key:List Bool) (value:Bool):Memory:=Function.update m key value

def readFrom (m:Memory) (key:ℕ→List Bool) (j:ℕ):ℕ→List Bool×ℕ
  | 0=>([],0)
  | r+1=>let tail:=readFrom m key (j+1) r;(m (key j)::tail.1,price (key j)+tail.2)

def writeFrom (m:Memory) (key:ℕ→List Bool) (j:ℕ):List Bool→Memory×ℕ
  | []=>(m,0)
  | b::bs=>let tail:=writeFrom (put m (key j) b) key (j+1) bs;(tail.1,price (key j)+tail.2)

theorem read_bits (m:Memory) (key:ℕ→List Bool) (j r:ℕ):
    (readFrom m key j r).1=List.ofFn (fun i:Fin r=>m (key (j+i.val))):=by
  induction r generalizing j with
  | zero=>simp [readFrom]
  | succ r ih=>
    rw [List.ofFn_succ,readFrom,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.add_succ,Nat.succ_add]

theorem read_price (m:Memory) (key:ℕ→List Bool) (j r p:ℕ) (charge:∀i,price (key i)=p):
    (readFrom m key j r).2=r*p:=by
  induction r generalizing j with
  | zero=>simp [readFrom]
  | succ r ih=>simp only [readFrom,charge,ih,Nat.succ_mul];omega

theorem write_price (m:Memory) (key:ℕ→List Bool) (j p:ℕ) (bs:List Bool) (charge:∀i,price (key i)=p):
    (writeFrom m key j bs).2=bs.length*p:=by
  induction bs generalizing m j with
  | nil=>simp [writeFrom]
  | cons b bs ih=>simp only [writeFrom,charge,ih,List.length_cons,Nat.succ_mul];omega

theorem write_other (m:Memory) (key:ℕ→List Bool) (j:ℕ) (bs:List Bool) (a:List Bool)
    (away:∀i,j ≤ i → i<j+bs.length → a≠key i):(writeFrom m key j bs).1 a=m a:=by
  induction bs generalizing m j with
  | nil=>rfl
  | cons b bs ih=>
    change (writeFrom (put m (key j) b) key (j+1) bs).1 a=m a
    rw [ih]
    · exact Function.update_of_ne (away j (by omega) (by simp only [List.length_cons];omega)) ..
    · intro i lo hi;apply away i (by omega);simp only [List.length_cons];omega

theorem write_bits (m:Memory) (key:ℕ→List Bool) (j:ℕ) (bs:List Bool)
    (separate:∀i k,j ≤ i → i<j+bs.length → j ≤ k → k<j+bs.length → key i=key k → i=k) (i:Fin bs.length):
    (writeFrom m key j bs).1 (key (j+i.val))=bs[i]:=by
  induction bs generalizing m j with
  | nil=>exact Fin.elim0 i
  | cons b bs ih=>
    refine Fin.cases ?_ (fun i=>?_) i
    · change (writeFrom (put m (key j) b) key (j+1) bs).1 (key (j+0))=b
      rw [Nat.add_zero,write_other]
      · exact Function.update_self ..
      · intro k lo hi eq;have same:=separate j k (by omega) (by simp only [List.length_cons];omega) (by omega) (by simp only [List.length_cons];omega) eq
        omega
    · change (writeFrom (put m (key j) b) key (j+1) bs).1 (key (j+(i.val+1)))=bs[i]
      rw [show j+(i.val+1)=j+1+i.val by omega]
      exact ih (put m (key j) b) (j+1) (fun u v a b c d eq=>separate u v (by omega) (by simp only [List.length_cons];omega) (by omega) (by simp only [List.length_cons];omega) eq) i

theorem price_at (U:ℕ) {a:Fin n→ℕ} (v:Fin n) (x:Interface a v) (j:ℕ):
    price (address U v x j)=2*(1+2*U.size+a v)+1:=by rw [price,address_len]

end Paper7.RegionHierarchy.Tables
#print axioms Paper7.RegionHierarchy.Tables.write_bits
#print axioms Paper7.RegionHierarchy.Tables.read_price


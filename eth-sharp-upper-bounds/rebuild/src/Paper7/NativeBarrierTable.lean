import Paper7.NativeBarrierMatrix

namespace Paper7.NativeBarrier
open CanonicalLift Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev Ports (h:ℕ):=Fin h⊕Fin h
def significance {h:ℕ}:Ports h→ℕ:=Sum.elim Fin.val Fin.val
def number {h:ℕ} (x:Ports h→Bool):ℕ:=∑i,if x i then 2^significance i else 0
def tableNat (h:ℕ) (x:Ports h→Bool):ℕ:=1+a h*(number x%q h)
def table (R:Type) [CommRing R] (h:ℕ) (x:Ports h→Bool):R:=tableNat h x
def switches (h:ℕ) (i j:Fin (q h)):Ports h→Bool:=Sum.elim (bits h i) (bits h j)

theorem number_switches (h:ℕ) (i j:Fin (q h)):number (switches h i j)=i.val+j.val:=by
  rw [number,Fintype.sum_sum_type]
  exact congrArg₂ (·+·) (bits_value h i) (bits_value h j)

theorem table_register (R:Type) [CommRing R] (h:ℕ) (i j:Fin (q h)):
    table R h (switches h i j)=register R h i j:=by
  rw [table,tableNat,number_switches]
  simp only [register,cyclic,a,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]

theorem modulus (h:ℕ):a h*q h=2^precision h:=by
  simp only [a,q,precision,show 2*h=h+h by omega,pow_succ,pow_add]
  ring

theorem representative (h:ℕ) (x:Ports h→Bool):0<tableNat h x∧tableNat h x<2^precision h:=by
  have rem:number x%q h<q h:=Nat.mod_lt _ (Nat.two_pow_pos h)
  have large:2≤a h:=by unfold a;have:=Nat.one_le_two_pow (n:=h);dsimp [q];omega
  have step:=Nat.mul_le_mul_left (a h) (Nat.succ_le_of_lt rem)
  rw [Nat.mul_succ] at step
  rw [←modulus]
  unfold tableNat
  omega

theorem nilpotent_product {R I:Type*} [CommRing R] [Fintype I] (c:R) (nil:c*c=0) (f:I→R):
    (∏i:I,(1+c*f i))=1+c*(∑i:I,f i):=by
  classical
  have induct (s:Finset I):(∏i∈s,(1+c*f i))=1+c*(∑i∈s,f i):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert i s hi ih=>
      rw [prod_insert hi,sum_insert hi,ih]
      calc
        _=1+c*(f i+∑j∈s,f j)+(c*c)*(f i*(∑j∈s,f j)):=by ring
        _=_:=by rw [nil,zero_mul,add_zero]
  exact induct univ

theorem creation_table {R:Type} [CommRing R] (h:ℕ) (nil:(2:R)^precision h=0) (x:Ports h→Bool):
    table R h x=∏i:Ports h,(1+(a h:R)*(if x i then (2:R)^significance i else 0)):=by
  have aq:(a h:R)*(q h:R)=0:=by
    rw [←Nat.cast_mul,modulus,Nat.cast_pow,Nat.cast_ofNat,nil]
  have aa:(a h:R)*(a h:R)=0:=by
    have eq:(a h:R)=2*(q h:R):=by simp [a]
    rw [eq]
    calc
      _=2*((a h:R)*(q h:R)):=by rw [eq];ring
      _=0:=by rw [aq,mul_zero]
  have residue:(a h:R)*((number x%q h:ℕ):R)=(a h:R)*(number x:R):=by
    have whole:=congrArg (fun n:ℕ=>(a h:R)*(n:R)) (Nat.mod_add_div (number x) (q h))
    simp only [Nat.cast_add,Nat.cast_mul,mul_add,←mul_assoc,aq,zero_mul,add_zero] at whole
    exact whole
  rw [nilpotent_product _ aa]
  have sum:(∑i:Ports h,if x i then (2:R)^significance i else 0)=(number x:R):=by
    simp only [number,Nat.cast_sum,Nat.cast_ite,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero]
  rw [sum]
  change ((1+a h*(number x%q h):ℕ):R)=_
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,residue]

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.table_register
#print axioms Paper7.NativeBarrier.representative
#print axioms Paper7.NativeBarrier.creation_table

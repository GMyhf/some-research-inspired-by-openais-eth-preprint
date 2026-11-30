import Paper7.RegionTableTapeSeek

namespace Paper7.RegionHierarchy.Tables.SequentialTable
open WordSimulation.MultiTape FiniteThreshold

theorem scaled (xs:List Bool) (p:ℕ):BinaryLoader.value xs p=p*2^xs.length+BinaryLoader.value xs 0:=by
  induction xs generalizing p with
  | nil=>simp [BinaryLoader.value]
  | cons b bs ih=>
    change BinaryLoader.value bs (2*p+b.toNat)=p*2^(bs.length+1)+BinaryLoader.value bs (2*0+b.toNat)
    rw [ih (2*p+b.toNat),ih (2*0+b.toNat),pow_succ];ring

theorem numbered (x:Fin n→Bool):BinaryLoader.value (List.ofFn x) 0=number x:=by
  induction n with
  | zero=>simp [BinaryLoader.value,number]
  | succ n ih=>
    rw [List.ofFn_succ]
    change BinaryLoader.value (List.ofFn (fun i:Fin n=>x i.succ)) (2*0+(x 0).toNat)=_
    rw [scaled,List.length_ofFn,ih,number];cases x 0 <;>simp

theorem same_number (xs ys:List Bool) (len:xs.length=ys.length) (value:BinaryLoader.value xs 0=BinaryLoader.value ys 0):xs=ys:=by
  let x:Fin xs.length→Bool :=fun j=>xs[j.val]
  let y:Fin xs.length→Bool:=fun j=>ys[j.val]'(j.isLt.trans_eq len)
  have xe:List.ofFn x=xs:=by apply List.ext_getElem (by simp);intros;simp only [List.getElem_ofFn,x]
  have ye:List.ofFn y=ys:=by apply List.ext_getElem (by simpa only [List.length_ofFn] using len);intros;rw [List.getElem_ofFn]
  rw [←xe,←ye,numbered,numbered] at value
  exact xe.symm.trans ((congrArg List.ofFn (number_injective _ value)).trans ye)

theorem canonical (xs:List Bool):BinaryLoader.binary (BinaryLoader.value (true::xs) 0)=true::xs:=by
  let N:=BinaryLoader.value (true::xs) 0
  have eq:N=2^xs.length+BinaryLoader.value xs 0:=by
    change BinaryLoader.value xs 1=_;rw [scaled,Nat.one_mul]
  have upper:N<2^(xs.length+1):=address_upper (true::xs) 0 |>.trans_eq (by simp)
  have lo:xs.length<N.size:=Nat.lt_size.mpr (eq ▸ Nat.le_add_right ..)
  have hi:N.size≤xs.length+1:=Nat.size_le.mpr upper
  apply same_number
  · rw [BinaryLoader.binary_length,List.length_cons];change N.size=xs.length+1;omega
  · exact BinaryLoader.binary_value N

def physical (m:Memory) (z:ℤ):Bool:=if z<0 then false else m (BinaryLoader.binary z.toNat)

theorem physical_at (m:Memory) (xs:List Bool):physical m ((BinaryLoader.value (true::xs) 0:ℕ):ℤ)=m (true::xs):=by
  simp [physical,canonical]

end Paper7.RegionHierarchy.Tables.SequentialTable
#print axioms Paper7.RegionHierarchy.Tables.SequentialTable.canonical


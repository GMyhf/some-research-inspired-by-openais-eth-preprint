import Paper7.RegionTableCharges
import Paper7.WordMultiTapePlacedState

namespace Paper7.RegionHierarchy.Tables.SequentialTable
open WordSimulation.MultiTape

def lanes:=Placement.Layout.refl 4
def tracks:=Placement.Layout.prefix (by decide:2≤4)

def source (mem:ℤ→Bool):Config 3 4 4:=
  ⟨fun _=>false,fun _=>0,fun i z h=>if h=2 ∧ i=1 then mem z else decide (h=3 ∧ z=0)⟩

def image (xs:List Bool) (mem:ℤ→Bool) (pos index:ℕ):Config 3 4 4:=
  Placement.fill lanes tracks (source mem) (BinaryLoader.config xs ⟨.read,pos,index,0⟩)
def seeker:=Placement.machine lanes tracks BinaryLoader.machine

theorem heads (xs:List Bool) (m:ℤ→Bool) (pos index:ℕ) (i:Fin 4):
    (image xs m pos index).head i=![((pos:ℕ):ℤ),((index:ℕ):ℤ),0,0] i:=by fin_cases i <;>rfl

theorem media (xs:List Bool) (m:ℤ→Bool) (pos index:ℕ):(image xs m pos index).tape=(image xs m 0 0).tape:=rfl
theorem retained (xs:List Bool) (m:ℤ→Bool) (pos index:ℕ) (z:ℤ):(image xs m pos index).tape 1 z 2=m z:=rfl
theorem origin (xs:List Bool) (m:ℤ→Bool) (pos index:ℕ) (i:Fin 4) (z:ℤ):(image xs m pos index).tape i z 3=decide (z=0):=by
  change (if (3:Fin 4)=2 ∧ i=1 then m z else decide ((3:Fin 4)=3 ∧ z=0))=decide (z=0)
  simp

theorem arrived (xs:List Bool) (m:ℤ→Bool):
    let t:=BinaryLoader.work xs 0;let v:=BinaryLoader.value xs 0
    run seeker (image xs m 0 0) t=image xs m xs.length v ∧
    seeker.table[code (read (image xs m xs.length v))]=none ∧ t≤xs.length*(4*v+3):=by
  obtain ⟨walk,stop,fee⟩:=BinaryLoader.loaded xs
  refine ⟨?_,?_,fee⟩
  · change run (Placement.machine _ _ _) (Placement.fill _ _ _ _) _=_
    rw [Placement.run_fill,walk];rfl
  · apply (Placement.stopped_exact ..).mpr;rw [image,Placement.restrict_fill];exact stop

theorem address_upper (xs:List Bool) (p:ℕ):BinaryLoader.value xs p<(p+1)*2^xs.length:=by
  induction xs generalizing p with
  | nil=>simp [BinaryLoader.value]
  | cons b bs ih=>
    change BinaryLoader.value bs (2*p+b.toNat)<_
    apply (ih _).trans_le;simp only [List.length_cons,pow_succ]
    have lim:2*p+b.toNat+1≤(p+1)*2:=by have:=b.toNat_le;omega
    exact (Nat.mul_le_mul_right _ lim).trans_eq (by ring)

theorem bounded {a:Fin n→ℕ} (U:ℕ) (u:Fin n) (x:Interface a u) (j:ℕ) (m:ℤ→Bool):
    let key:=address U u x j;let idx:=BinaryLoader.value key 0;let t:=BinaryLoader.work key 0
    run seeker (image key m 0 0) t=image key m key.length idx ∧
      (run seeker (image key m 0 0) t).tape 1 ((run seeker (image key m 0 0) t).head 1) 2=m idx ∧
      t≤key.length*(4*(8*(U+1)^2*2^a u)+3):=by
  let key:=address U u x j;let idx:=BinaryLoader.value key 0
  obtain ⟨done_,_,ticks⟩:=arrived key m
  have lt:idx<2^key.length:=by simpa only [Nat.zero_add,Nat.one_mul] using address_upper key 0
  have cap:=lt.le.trans (address_cells U u x j)
  refine ⟨done_,?_,ticks.trans (Nat.mul_le_mul_left _ (by omega))⟩
  rw [done_,heads];exact retained key m key.length idx _

end Paper7.RegionHierarchy.Tables.SequentialTable
#print axioms Paper7.RegionHierarchy.Tables.SequentialTable.bounded


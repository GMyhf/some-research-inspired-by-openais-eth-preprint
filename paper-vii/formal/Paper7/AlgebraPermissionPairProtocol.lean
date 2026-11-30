import Paper7.AlgebraPermissionPairCircuit
import Paper7.AlgebraPermissionPairPacking

/-! One actual shared Boolean block recovers the packed sender's bits and
feeds those results, together with the receiver's own literal wires, into
the integer product. The word-valued output retains the complete count. -/
namespace Paper7.PermissionPairProtocol
open Finset NativeComplexity WordSimulation BinaryPanel PermissionPairPacking PermissionPairCircuit
variable {m w u:ℕ}

def literalWords (m w:ℕ):Block (Fin m) (Fin m×Fin w):=
  (Block.fork (.wire (id:Fin m→Fin m)) (.constant false)).project
    (fun p=>if p.2.val=0 then .inl p.1 else .inr ())

theorem literal_run (x:Fin m→Bool) (i:Fin m) (j:Fin w):
    (literalWords m w).run x (i,j)=enc w ((x i).toNat:ℤ) j:=by
  rw [wordBit]
  by_cases h:j.val=0 <;> cases b:x i <;> simp [literalWords,Block.run,h,b]
  exact Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) h)

def ports (m w u:ℕ) (hu:0<u):Block (Inputs m) (Inputs m×Fin w):=
  (Block.fork (.seq (.wire Sum.inl) (decode m u w hu)) (.seq (.wire Sum.inr) (literalWords m w))).project
    (fun p=>p.1.elim (fun j=>.inl (j,p.2)) (fun j=>.inr (j,p.2)))

theorem ports_run (hu:0<u) (x y:Fin m→Bool):
    (ports m w u hu).run (Sum.elim x y)=IntegerCircuit.words w (bitValue x y):=by
  funext p;rcases p with ⟨i,j⟩;cases i with
  | inl i=>exact decode_run hu x i j
  | inr i=>exact literal_run y i j

def finish (m w:ℕ) (d:Bool):Block (Inputs m×Fin w) (Fin w):=
  (IntegerCircuit.compile w (all m d)).project (fun j=>((),j))

def program (m u w:ℕ) (hu:0<u) (d:Bool):Block (Inputs m) (Fin w):=
  .seq (ports m w u hu) (finish m w d)

theorem run (hu:0<u) (d:Bool) (x y:Fin m→Bool):
    (program m u w hu d).run (Sum.elim x y)=enc w (∏i,value d (x i) (y i):ℕ):=by
  funext j;change (finish _ _ _).run ((ports _ _ _ _).run _) j=_
  rw [ports_run];change (IntegerCircuit.compile w _).run (IntegerCircuit.words w _) ((),j)=_
  rw [IntegerCircuit.run];change enc w ((all _ _).run _ ()) j=_;rw [all_run]

def polynomial (m:ℕ):=4+PermissionPhysicalCost.polynomial (m+1)+5*m*gateBudget (m+1)

theorem cost (hm:0<m) (d:Bool):(program m (blockLength m) (m+1) (positive hm) d).gates≤polynomial m:=by
  have first:=PermissionPairPacking.cost hm
  have last:=IntegerCircuit.cost (B:=m+1) (all m d)
  have suffix:(finish m (m+1) d).gates≤2+5*m*gateBudget (m+1):=by
    rw [finish,Block.gates_project];exact last.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (all_cost m d)) _)
  change (ports _ _ _ _).gates+(finish _ _ _).gates≤_
  rw [ports,Block.gates_project]
  change (0+(decode m (blockLength m) (m+1) (positive hm)).gates+(0+1))+(finish m (m+1) d).gates≤_
  unfold polynomial;omega

theorem exact_word (d:Bool) (x y:Fin m→Bool):
    (BitVec.ofInt (m+1) (∏i,value d (x i) (y i):ℕ)).toNat=∏i,value d (x i) (y i):=by
  rw [BitVec.ofInt_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fits d x y)]

#print axioms run
#print axioms cost
#print axioms exact_word
end Paper7.PermissionPairProtocol

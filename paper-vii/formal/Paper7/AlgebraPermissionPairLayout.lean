import Paper7.AlgebraPermissionPairProtocol

/-! An ordinary pair can have both ports on either side of a cut. The
public address map sends a port either to its slot in the one packed word
or directly to a physical receiver wire. -/
namespace Paper7.PermissionPairLayout
open NativeComplexity WordSimulation PermissionPairPacking PermissionPairCircuit PermissionPairProtocol
open BinaryPanel (enc gateBudget)
open PermissionBudget (blocks)
variable {U:Type} {k r u w:ℕ}

def localWires (U:Type) (w:ℕ):Block U (U×Fin w):=
  (Block.fork (.wire (id:U→U)) (.constant false)).project (fun p=>if p.2.val=0 then .inl p.1 else .inr ())

theorem local_run (x:U→Bool) (i:U) (j:Fin w):
    (localWires U w).run x (i,j)=enc w ((x i).toNat:ℤ) j:=by
  rw [wordBit]
  by_cases h:j.val=0 <;> cases b:x i <;> simp [localWires,Block.run,h,b]
  exact Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) h)

def ports (layout:Inputs k→Fin r⊕U) (w u:ℕ) (hu:0<u):Block (Fin r⊕U) (Inputs k×Fin w):=
  (Block.fork (.seq (.wire Sum.inl) (decode r u w hu)) (.seq (.wire Sum.inr) (localWires U w))).project
    (fun p=>(layout p.1).elim (fun j=>.inl (j,p.2)) (fun j=>.inr (j,p.2)))

theorem ports_run (layout:Inputs k→Fin r⊕U) (hu:0<u) (x:Fin r→Bool) (y:U→Bool):
    (ports layout w u hu).run (Sum.elim x y)=IntegerCircuit.words w (fun p=>((Sum.elim x y (layout p)).toNat:ℤ)):=by
  funext p;rcases p with ⟨i,j⟩
  cases h:layout i with
  | inl t=>simpa only [ports,Block.run_project,Block.run,h,Sum.elim_inl,IntegerCircuit.words] using decode_run hu x t j
  | inr t=>simpa only [ports,Block.run_project,Block.run,h,Sum.elim_inr,IntegerCircuit.words] using local_run y t j

def program (layout:Inputs k→Fin r⊕U) (w u:ℕ) (hu:0<u) (d:Bool):Block (Fin r⊕U) (Fin w):=
  .seq (ports layout w u hu) (finish k w d)

theorem run (layout:Inputs k→Fin r⊕U) (hu:0<u) (d:Bool) (x:Fin r→Bool) (y:U→Bool):
    let a:=fun i=>Sum.elim x y (layout (Sum.inl i))
    let b:=fun i=>Sum.elim x y (layout (Sum.inr i))
    (program layout w u hu d).run (Sum.elim x y)=enc w (∏i,value d (a i) (b i):ℕ):=by
  dsimp only;funext j
  change (finish _ _ _).run ((ports _ _ _ _).run _) j=_
  rw [ports_run];change (IntegerCircuit.compile w _).run (IntegerCircuit.words w _) ((),j)=_
  rw [IntegerCircuit.run];change enc w ((all _ _).run _ ()) j=_
  have equal:(fun p:Inputs k=>((Sum.elim x y (layout p)).toNat:ℤ))=
      bitValue (fun i=>Sum.elim x y (layout (Sum.inl i))) (fun i=>Sum.elim x y (layout (Sum.inr i))):=by funext p;cases p <;> rfl
  rw [equal,all_run]

def length (r:ℕ):ℕ:=if 0<r then blockLength r else 1

theorem positive (r:ℕ):0<length r:=by by_cases h:0<r <;> simp [length,h,PermissionPairPacking.positive]

theorem rounds (r:ℕ):blocks r (length r)*Nat.clog 2 (r+1)≤4*r:=by
  cases r with
  | zero=>simp [length,blocks]
  | succ r=>simpa only [length,if_pos (Nat.succ_pos r)] using PermissionPairPacking.phases (Nat.succ_pos r)

theorem price (layout:Inputs k→Fin r⊕U) (d:Bool) (s:ℕ) (kw:k+1≤s) (rs:r≤s) (room:2≤s) (rplus:r+1≤s):
    (program layout (k+1) (length r) (positive r) d).gates≤4+PermissionPhysicalCost.polynomial s+5*k*gateBudget (k+1):=by
  let u:=length r
  let q:=PermissionDecoderCircuit.width u (k+1) (blocks r u)
  have power:2^u≤s:=by
    by_cases h:0<r
    · simpa only [u,length,if_pos h,blockLength] using (Nat.pow_log_le_self 2 (by omega:r+1≠0)).trans rplus
    · simpa [u,length,h] using room
  have small:u≤s:=(Nat.le_of_lt (Nat.lt_two_pow_self (n:=u))).trans power
  have bs:blocks r u≤2*s:=(Nat.div_le_self ..).trans (by omega)
  have cs:PermissionBlockFeatures.cap u≤s:=(Nat.sub_le ..).trans power
  have bitRoom:q≤PermissionPhysicalCost.maxWidth s:=by
    have lim:=Nat.mul_le_mul bs cs
    dsimp [q,PermissionPhysicalCost.maxWidth];rw [PermissionDecoderCircuit.width_eq];nlinarith
  have bound_:=PermissionPhysicalCost.gates rs small power bitRoom
  have dec:blocks r u*PermissionBlockCircuit.price u q≤PermissionPhysicalCost.polynomial s:=(Nat.le_add_left ..).trans bound_
  have preCost:=(decode_price (w:=k+1) (positive r) (Nat.le_refl q)).trans (Nat.add_le_add_left dec 1)
  change (decode r u (k+1) (positive r)).gates≤1+PermissionPhysicalCost.polynomial s at preCost
  have suffix:(finish k (k+1) d).gates≤2+5*k*gateBudget (k+1):=by
    rw [finish,Block.gates_project];exact (IntegerCircuit.cost _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (all_cost k d)) _)
  change (ports _ _ _ _).gates+(finish _ _ _).gates≤_
  rw [ports,Block.gates_project]
  change (0+(decode r u (k+1) (positive r)).gates+(0+1))+(finish k (k+1) d).gates≤_
  omega

#print axioms run
#print axioms rounds
#print axioms price
end Paper7.PermissionPairLayout

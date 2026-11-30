import Paper7.AlgebraPermissionPhysicalDecoder
import Paper7.AlgebraPermissionPhysicalCost

/-! The physical sender word is its canonical vector of literal bits. Only
zero padding is wired to the decoder's wider arithmetic input. -/
namespace Paper7.PermissionPairPacking
open WordSimulation BinaryPanel PermissionBudget PermissionDecoderCircuit PermissionBlockFeatures PermissionPhysicalDecoder
variable {m q w u:ℕ}

def pack (x:Fin m→Bool):ℕ:=(BitVec.ofBoolListLE (List.ofFn x)).toNat

theorem bounded (x:Fin m→Bool):pack x<2^m:=by simpa only [List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn x)).isLt

theorem bit (x:Fin m→Bool) (i:ℕ):(pack x).testBit i=if h:i<m then x ⟨i,h⟩ else false:=by
  change (BitVec.ofBoolListLE (List.ofFn x)).getLsbD i=_
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD];by_cases h:i<m <;> simp [h]

def pad (m q:ℕ):Block (Fin m) (Fin q):=
  (Block.fork (.wire (id:Fin m→Fin m)) (.constant false)).project (fun i=>if h:i.val<m then .inl ⟨i.val,h⟩ else .inr ())

theorem pad_cost (m q:ℕ):(pad m q).gates=1:=rfl

theorem wordBit (n:ℕ) (i:Fin w):enc w (n:ℤ) i=n.testBit i.val:=by
  simp only [enc,bits,BitVec.ofInt_natCast,BitVec.getLsbD_ofNat,decide_eq_true i.isLt,Bool.true_and]

theorem pad_run (x:Fin m→Bool):(pad m q).run x=enc q (pack x):=by
  funext i;rw [wordBit,bit];by_cases h:i.val<m <;> simp [pad,Block.run_project,Block.run,h]

def decode (m u w:ℕ) (hu:0<u):Block (Fin m) (Fin m×Fin w):=
  .seq (pad m (width u w (blocks m u))) ((batch u w (blocks m u)).project
    (fun b=>((address hu b.1).1,(address hu b.1).2,b.2)))

theorem decode_run (hu:0<u) (x:Fin m→Bool) (i:Fin m) (j:Fin w):
    (decode m u w hu).run x (i,j)=enc w ((x i).toNat:ℤ) j:=by
  change (batch u w _).run ((pad _ _).run x) _=_
  rw [pad_run,PermissionDecoderCircuit.run]
  have ix:u*(address hu i).1.val+(address hu i).2.val=i.val:=(Nat.add_comm ..).trans (Nat.mod_add_div i.val u)
  rw [ix,bit];simp only [dif_pos i.isLt]

theorem decode_price (hu:0<u) (room:width u w (blocks m u)≤q):
    (decode m u w hu).gates≤1+blocks m u*PermissionBlockCircuit.price u q:=by
  change 1+((batch u w (blocks m u)).project _).gates≤_
  rw [Block.gates_project];exact Nat.add_le_add_left (PermissionDecoderCircuit.cost _ _ _ _ room) 1

def blockLength (m:ℕ):=Nat.log 2 (m+1)
theorem positive {m:ℕ} (hm:0<m):0<blockLength m:=Nat.log_pos (by decide) (by omega)

theorem phases (hm:0<m):
    blocks m (blockLength m)*Nat.clog 2 (m+1)≤4*m:=by
  let u:=blockLength m
  have hu:0<u:=positive hm
  have power:2^u≤m+1:=Nat.pow_log_le_self 2 (by omega)
  have um:u≤m:=by have h:u<2^u:=Nat.lt_two_pow_self;omega
  have uc:Nat.clog 2 (m+1)≤u+1:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) _))
  have rounded:blocks m u*u≤m+u-1:=Nat.div_mul_le_self ..
  change blocks m u*Nat.clog 2 (m+1)≤4*m
  calc _≤blocks m u*(2*u):=Nat.mul_le_mul_left _ (by omega)
       _=2*(blocks m u*u):=by ring
       _≤4*m:=by omega

theorem width_bound (hm:0<m):width (blockLength m) (m+1) (blocks m (blockLength m))≤PermissionPhysicalCost.maxWidth (m+1):=by
  let u:=blockLength m
  have up:2^u≤m+1:=Nat.pow_log_le_self 2 (by omega)
  have us:u≤m+1:=(Nat.le_of_lt (Nat.lt_two_pow_self (n:=u))).trans up
  have bs:blocks m u≤2*(m+1):=(Nat.div_le_self ..).trans (by omega)
  have cap_:cap u≤m+1:=(Nat.sub_le ..).trans up
  have size:=Nat.mul_le_mul bs cap_
  rw [width_eq];change m+1+blocks m u*cap u≤1024*(m+1+1)^2;nlinarith

theorem cost (hm:0<m):(decode m (blockLength m) (m+1) (positive hm)).gates≤1+PermissionPhysicalCost.polynomial (m+1):=by
  let u:=blockLength m
  let q:=width u (m+1) (blocks m u)
  have power:2^u≤m+1:=Nat.pow_log_le_self 2 (by omega)
  have small:u≤m+1:=(Nat.le_of_lt (Nat.lt_two_pow_self (n:=u))).trans power
  have h:=PermissionPhysicalCost.gates (by omega:m≤m+1) small power (width_bound hm)
  have price:blocks m u*PermissionBlockCircuit.price u q≤PermissionPhysicalCost.polynomial (m+1):=(Nat.le_add_left ..).trans h
  exact (decode_price (positive hm) (Nat.le_refl q)).trans (Nat.add_le_add_left price 1)

#print axioms bounded
#print axioms decode_run
#print axioms phases
#print axioms cost
end Paper7.PermissionPairPacking

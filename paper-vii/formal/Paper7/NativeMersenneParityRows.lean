import Paper7.NativeMersennePhysicalSlots

/-! Original row indices in a full packet are in bijection with the
even or odd physical slots belonging to their actual six-bit label. -/
namespace Paper7.NativeMersenne
open NativePhysicalSlots NativePackets NativeTiles FinitePrecision NativeCauchy ModeLabels

theorem label_injective {A:Type*} (s:Bool→A) (h:s false≠s true):Function.Injective s:=by
  intro x y e;cases x <;>cases y <;>simp_all

def bitNumber (b:Bool):ℕ:=if b then 1 else 0

theorem parity_slot (b:Bool) (i:ℕ):digit 0 (2*i+bitNumber b)=b:=by
  cases b <;>simp [digit,bitNumber,Nat.add_mod]

theorem actual_parity (x:ℕ):bitNumber (digit 0 x)=x%2:=by
  have r:=Nat.mod_lt x (by decide:0<2)
  simp only [digit,pow_zero,zero_add,pow_one,bitNumber,decide_eq_true_eq]
  split <;>omega

theorem doubled (a:ℕ) (ha:0<a):2*(2^a/2)=2^a:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ,Nat.mul_div_cancel _ (by decide:0<2),Nat.mul_comm]

def parityRows (a:ℕ) (ha:0<a) (s:Symbols B groups) (p:Fin B) (cross:s p false≠s p true) (b:Bool):
    Fin (2^a/2)≃Fin (((fullSheet a B).tile s 0).rows p (s p (!b))):=by
  let S:={x:Fin (2^a) // rowTag s 0 p x=s p (!b)}
  let e:Fin (2^a/2)≃S:=
    {toFun:=fun i=>⟨⟨2*i.val+bitNumber b,by
       have bound:=i.isLt;have m:=doubled a ha;have bb:bitNumber b≤1:=by cases b <;>decide
       omega⟩,by simp only [rowTag,parity_slot]⟩,
     invFun:=fun x=>⟨x.val.val/2,by have m:=doubled a ha;have hx:=x.val.isLt;omega⟩,
     left_inv:=by intro i;apply Fin.ext;have bb:bitNumber b≤1:=by cases b <;>decide
                  change (2*i.val+bitNumber b)/2=i.val;omega,
     right_inv:=by intro x;apply Subtype.ext;apply Fin.ext
                   have g:s p (!(digit 0 x.val.val))=s p (!b):=x.property
                   have bit:digit 0 x.val.val=b:=by simpa using congrArg Bool.not (label_injective (s p) cross g)
                   have val_:=actual_parity x.val.val;rw [bit] at val_
                   change 2*(x.val.val/2)+bitNumber b=x.val.val;omega}
  exact e.trans (rowSlots a s p (s p (!b))).symm

theorem parity_position (a:ℕ) (ha:0<a) (s:Symbols B groups) (p:Fin B) (cross:s p false≠s p true)
    (b:Bool) (i:Fin (2^a/2)):
    (rowSlots a s p (s p (!b)) (parityRows a ha s p cross b i)).val.val=2*i.val+bitNumber b:=by
  unfold parityRows;rw [Equiv.trans_apply,Equiv.apply_symm_apply];rfl

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.parity_position

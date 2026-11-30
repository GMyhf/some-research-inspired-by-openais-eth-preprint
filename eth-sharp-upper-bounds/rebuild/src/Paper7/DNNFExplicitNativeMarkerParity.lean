import Paper7.DNNFExplicitNativeMarkerNumbers

/-! A single binary word of at most twice the slot range encodes all
partial parities of the two slot words. The least bit is zero; each
successor toggles exactly when both current operand digits are set. -/
namespace Paper7.DNNF.Explicit.NativeMarker
open MarkerBatch
def partialDot (b x:ℕ):ℕ→Bool
  | 0=>false
  | j+1=>Bool.xor (partialDot b x j) (b.testBit j && x.testBit j)

def Carries (a b x w:ℕ):Prop:=w.testBit 0=false ∧ ∀j<a,
  w.testBit (j+1)=Bool.xor (w.testBit j) (b.testBit j && x.testBit j)

theorem determined {a b x w:ℕ} (ok:Carries a b x w) (j:ℕ) (bound:j≤a):w.testBit j=partialDot b x j:=by
  induction j with
  | zero=>exact ok.1
  | succ j ih=>rw [ok.2 j (by omega),partialDot,ih (by omega)]

theorem carry_exists (a b x:ℕ):∃w<2*2^a,Carries a b x w:=by
  let p:Vec (a+1):=fun i=>if partialDot b x i.val then 1 else 0
  let w:=vectorNum (a+1) p
  have word:encode w=p:=(decoded w).symm.trans ((vectorNum (a+1)).symm_apply_apply p)
  have digit (j:Fin (a+1)):w.val.testBit j.val=partialDot b x j.val:=by
    have eq:=congrFun word j
    change (if w.val.testBit j.val then (1:Bit) else 0)=(if partialDot b x j.val then 1 else 0) at eq
    cases e:w.val.testBit j.val <;>cases h:partialDot b x j.val <;>simp_all
  refine ⟨w.val,w.isLt.trans_eq (by rw [pow_succ,Nat.mul_comm]),?_,?_⟩
  · exact digit 0
  · intro j hj;rw [digit ⟨j+1,by omega⟩,digit ⟨j,by omega⟩];rfl

theorem partial_sum (a b x:ℕ):
    (if partialDot b x a then (1:Bit) else 0)=
      ∑i:Fin a,(if b.testBit i.val then (1:Bit) else 0)*(if x.testBit i.val then (1:Bit) else 0):=by
  induction a with
  | zero=>simp [partialDot]
  | succ a ih=>
    rw [Fin.sum_univ_castSucc]
    change (if partialDot b x (a+1) then (1:Bit) else 0)=
      (∑i:Fin a,(if b.testBit i.val then (1:Bit) else 0)*(if x.testBit i.val then (1:Bit) else 0))+
      (if b.testBit a then (1:Bit) else 0)*(if x.testBit a then (1:Bit) else 0)
    rw [←ih,partialDot]
    generalize partialDot b x a=p;generalize b.testBit a=r;generalize x.testBit a=s
    cases p <;>cases r <;>cases s <;>decide

theorem parity_sign (b x:Fin (2^a)):(partialDot b.val x.val a=false) ↔ dot (encode b) (encode x)=0:=by
  have eq:=partial_sum a b.val x.val
  change (if partialDot b.val x.val a then (1:Bit) else 0)=dot (encode b) (encode x) at eq
  rw [←eq];cases partialDot b.val x.val a <;>decide

end Paper7.DNNF.Explicit.NativeMarker
#print axioms Paper7.DNNF.Explicit.NativeMarker.parity_sign

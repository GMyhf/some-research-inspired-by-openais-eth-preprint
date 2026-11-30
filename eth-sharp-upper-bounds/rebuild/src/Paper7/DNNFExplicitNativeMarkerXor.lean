import Paper7.DNNFExplicitNativePublicParity

/-! Normalize a physical marker packet to its zero-leading orbit
representative, using a bounded Boolean test on all binary slot
digits. Both directions use the same xor relation. -/
namespace Paper7.DNNF.Explicit.NativeMarker
open MarkerBatch WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open WordSimulation.Bitonic WordSimulation.Bitonic.PublicTrace PermissionBarePublicFormula

def xorWord (T x y z:Term d):Test d:=everyMask T
  (iff_ (maskTest index z.up) (xor_ (maskTest index x.up) (maskTest index y.up)))

theorem xor_bits (T x y z:Term d) (v:Fin d→ℕ) (size:T.eval v=2^a):
    (xorWord T x y z).holds v ↔ ∀j<a,(z.eval v).testBit j=Bool.xor ((x.eval v).testBit j) ((y.eval v).testBit j):=by
  rw [xorWord,every _ _ _ size]
  apply forall_congr';intro j;apply forall_congr';intro _
  let where_:=extend v (2^j);have mask_:(index (k:=d)).eval where_=slots j:=by rw [slots_pow,index_value]
  rw [iff_ok,mask_correct _ _ _ mask_,xor_ok,mask_correct _ _ _ mask_,mask_correct _ _ _ mask_]
  simp only [where_,Term.lifted]
  generalize (x.eval v).testBit j=p;generalize (y.eval v).testBit j=q;generalize (z.eval v).testBit j=r
  cases p <;>cases q <;>cases r <;>decide

theorem xor_vector (x y z:Fin (2^a)):
    (∀j<a,z.val.testBit j=Bool.xor (x.val.testBit j) (y.val.testBit j)) ↔ encode z=encode x+encode y:=by
  have one (i:Fin a):z.val.testBit i.val=Bool.xor (x.val.testBit i.val) (y.val.testBit i.val) ↔
      encode z i=(encode x+encode y) i:=by
    simp only [encode,Pi.add_apply];generalize z.val.testBit i.val=r;generalize x.val.testBit i.val=p;generalize y.val.testBit i.val=q
    cases r <;>cases p <;>cases q <;>decide
  exact ⟨fun h=>funext (fun i=>(one i).mp (h i.val i.isLt)),
    fun h j hj=>(one ⟨j,hj⟩).mpr (congrFun h ⟨j,hj⟩)⟩

def normalizeTest (T x tail dest first:Term d):Test d:=.both
  (.neg (.both (.eq first (.constant 0)) (.neg (.eq dest tail))))
  (.neg (.both (.neg (.eq first (.constant 0))) (.neg (xorWord T tail x dest))))

theorem normalized_ (T x tail dest first:Term d) (v:Fin d→ℕ) (X Y Z:Fin (2^a)) (s:Bit)
    (size:T.eval v=2^a) (xx:x.eval v=X.val) (yy:tail.eval v=Y.val) (zz:dest.eval v=Z.val) (ss:first.eval v=s.val):
    (normalizeTest T x tail dest first).holds v ↔ encode Z=normal (encode X) (s,encode Y):=by
  change ((¬(first.eval v=0 ∧ dest.eval v≠tail.eval v))∧¬(first.eval v≠0 ∧ ¬(xorWord T tail x dest).holds v))↔_
  rw [xor_bits _ _ _ _ _ size,xx,yy,zz,ss,xor_vector]
  rcases bit_cases s with h|h <;>subst s
  · simp only [ZMod.val_zero,ne_self_iff_false,false_and,not_false_eq_true,and_true,true_and,not_not,normal,if_true]
    exact ⟨fun h=>congrArg encode (Fin.ext h),fun h=>congrArg Fin.val (encode_injective h)⟩
  · simp [normal]

end Paper7.DNNF.Explicit.NativeMarker
#print axioms Paper7.DNNF.Explicit.NativeMarker.normalized_

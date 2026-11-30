import Paper7.PermissionBarePhysicalArithmetic
import Paper7.DNNFExplicitNativeMarkerXor
import Paper7.PermissionBareTurnWord

/-! Executable field operations for a complete source packet label,
its slot root and its marker orbit representative and sign. Every
output digit is verified against the full table alphabet. -/
namespace Paper7.PermissionBarePhysicalField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionBareTurnWord PermissionBareWordDigit
open DNNF.Explicit.NativeMarker SourceSeats MarkerBatch

def sixthRoot (w:Term k):Field k:=⟨w.plus (.constant 1),.pure_ (.eq (sixth index) w.up)⟩
theorem root_ (w:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (a t:ℕ) (eq:w.eval v=t^6):Exact (sixthRoot w) v m a t:=by
  refine ⟨?_,?_⟩
  · change t<w.eval v+1;rw [eq];exact Nat.lt_succ_of_le (Nat.le_pow (by decide))
  · intro y;change (sixth index).eval (extend v y)=w.up.eval (extend v y)↔_
    rw [sixth_value,index_value,Term.lifted,eq]
    exact ⟨fun h=>Nat.pow_left_injective (by decide:6≠0) h,congrArg (·^6)⟩

theorem four_ {p:Fin 4→Prop} (a:p 0) (b:p 1) (c:p 2) (d:p 3) (i:Fin 4):p i:=by fin_cases i <;>assumption
theorem three_ {p:Fin 3→Prop} (a:p 0) (b:p 1) (c:p 2) (i:Fin 3):p i:=by fin_cases i <;>assumption

def turnInstr:Instruction 4:=fun f out=>.pure_ (.both (less out (sixth (f 0))) (first (f 0) (f 1) (f 2) (f 3) out))
def turned (w:Term k) (t x p q:Field k):Field k:=execute ![t,x,p,q] w turnInstr
theorem turned_ (w:Term k) {t x p q:Field k} (c:Cell a 64) (s:Slot a)
    (wsize:w.eval e=64^a) (t_:Exact t e m cap (2^a)) (x_:Exact x e m cap s.val)
    (p_:Exact p e m cap (finFunctionFinEquiv c.1).val) (q_:Exact q e m cap (finFunctionFinEquiv c.2).val):
    Exact (turned w t x p q) e m cap (finFunctionFinEquiv (turn s c).1).val:=by
  let vals:Fin 4→ℕ:=![2^a,s.val,(finFunctionFinEquiv c.1).val,(finFunctionFinEquiv c.2).val]
  refine executed _ _ turnInstr e m cap vals _ (four_ t_ x_ p_ q_) ((finFunctionFinEquiv (turn s c).1).isLt.trans_eq wsize.symm) ?_
  intro n u out v args
  have size_:(sixth (u 0)).eval v=64^a:=scale _ _ (args 0)
  change (less out (sixth (u 0))).holds v ∧ (first _ _ _ _ _).holds v ↔ _
  rw [less_,size_]
  let real_:=finFunctionFinEquiv (turn s c).1
  by_cases small:out.eval v<64^a
  · let i:Fin (64^a):=⟨out.eval v,small⟩;let z:Word a 64:=finFunctionFinEquiv.symm i
    have name:out.eval v=(finFunctionFinEquiv z).val:=(congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply i)).symm
    rw [and_iff_right small,actual _ _ _ _ _ v s c z (args 0) (args 1) (args 2) (args 3) name]
    exact ⟨fun h=>name.trans (congrArg (fun w:Word a 64=>(finFunctionFinEquiv w).val) h),
      fun h=>finFunctionFinEquiv.injective (Fin.ext (name.symm.trans h))⟩
  · exact ⟨fun h=>False.elim (small h.1),fun h=>False.elim (small (h ▸ real_.isLt))⟩

def normalizedInstr:Instruction 4:=fun f out=>.pure_ (.both (less out (f 0)) (normalizeTest (f 0) (f 1) (f 2) out (f 3)))
def normalized (t x tail bit:Field k):Field k:=execute ![t,x,tail,bit] t.limit normalizedInstr
theorem normalized_field {t x tail bit:Field k} (X Y:Fin (2^a)) (s:Bit)
    (t_:Exact t e m cap (2^a)) (xx:Exact x e m cap X.val) (yy:Exact tail e m cap Y.val) (ss:Exact bit e m cap s.val):
    Exact (normalized t x tail bit) e m cap (vectorNum a (normal (encode X) (s,encode Y))).val:=by
  let result:=vectorNum a (normal (encode X) (s,encode Y))
  let vals:Fin 4→ℕ:=![2^a,X.val,Y.val,s.val]
  refine executed _ _ normalizedInstr e m cap vals result.val (four_ t_ xx yy ss) (result.isLt.trans t_.1) ?_
  intro n u out v args
  change (less out (u 0)).holds v∧(normalizeTest _ _ _ _ _).holds v ↔ _
  rw [less_,show (u 0).eval v=2^a from args 0]
  by_cases small:out.eval v<2^a
  · let i:Fin (2^a):=⟨out.eval v,small⟩
    rw [and_iff_right small,normalized_ _ _ _ _ _ v X Y i s (args 0) (args 1) (args 2) rfl (args 3)]
    have eq:encode i=(vectorNum a).symm i:=(decoded i).symm
    rw [eq];exact ⟨fun h=>congrArg Fin.val ((vectorNum a).symm_apply_eq.mp h),
      fun h=>(vectorNum a).symm_apply_eq.mpr (Fin.ext h)⟩
  · exact ⟨fun h=>False.elim (small h.1),fun h=>False.elim (small (h ▸ result.isLt))⟩

def signInstr:Instruction 3:=fun f out=>.pure_ (choose_ (signTest (f 0) (f 1) (f 2)) (.eq out (.constant 1)) (.eq out (.constant 0)))
def signValue (t x y:Field k):Field k:=execute ![t,x,y] (.constant 2) signInstr
theorem signed_field {t x y:Field k} (b d:Fin (2^a)) (t_:Exact t e m cap (2^a))
    (xx:Exact x e m cap b.val) (yy:Exact y e m cap d.val):
    Exact (signValue t x y) e m cap (decide (dot (encode b) (encode d)=0)).toNat:=by
  let vals:Fin 3→ℕ:=![2^a,b.val,d.val]
  refine executed _ _ signInstr e m cap vals _ (three_ t_ xx yy) (by change (decide (dot (encode b) (encode d)=0)).toNat<2;cases decide (dot (encode b) (encode d)=0) <;>decide) ?_
  intro n u out v args
  change (choose_ _ _ _).holds v↔_
  rw [choices,sign_ok _ _ _ _ (show (u 0).eval v=2^a from args 0),show (u 1).eval v=b.val from args 1,
    show (u 2).eval v=d.val from args 2,parity_sign]
  change ((_→ out.eval v=1)∧(¬_→ out.eval v=0))↔_
  by_cases h:dot (encode b) (encode d)=0 <;>simp [h]

end Paper7.PermissionBarePhysicalField
#print axioms Paper7.PermissionBarePhysicalField.turned_
#print axioms Paper7.PermissionBarePhysicalField.normalized_field
#print axioms Paper7.PermissionBarePhysicalField.signed_field

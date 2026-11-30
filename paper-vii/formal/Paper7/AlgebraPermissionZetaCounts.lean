import Paper7.AlgebraPermissionZetaMatrix

/-! Split each actual cycle's verifier bits across the declared arc cut.
The hard and soft entries on every input are the sums of, respectively,
point masses and subset indicators over those same accepted cycles. -/
namespace Paper7.PermissionZetaCounts
open Finset CopyCuts HamiltonianWitness HCSwitch PermanentEncoding PermissionBalancedCut PermissionZetaMatrix
open scoped Classical
variable {N K:ℕ}(C:Fin N×Fin N→Bool)(root:Fin N)(copy:Fin K)
abbrev HC (N:ℕ):=CycleSet (src (loopless N)) (dst (loopless N))
def half (c:Bool)(z:HC N):Side C c:=fun p=>z.val.val p.val

theorem at_false (x:Side C false)(y:Side C true)(e:CopyCuts.Edge N)(h:C e.val=false):fill C x y e=x ⟨e,h⟩:=by simp [fill,h]
theorem at_true (x:Side C false)(y:Side C true)(e:CopyCuts.Edge N)(h:C e.val=true):fill C x y e=y ⟨e,h⟩:=by simp [fill,h]

theorem exact_ (x:Side C false)(y:Side C true)(z:HC N):
    z.val.val=fill C x y ↔ x=half C false z ∧ y=half C true z:=by
  constructor
  · intro eq
    exact ⟨funext (fun p=>(at_false C x y p.val p.property).symm.trans (congrFun eq p.val).symm),
      funext (fun p=>(at_true C x y p.val p.property).symm.trans (congrFun eq p.val).symm)⟩
  · rintro ⟨rfl,rfl⟩;funext e;cases h:C e.val
    · exact (at_false C (half C false z) (half C true z) e h).symm
    · exact (at_true C (half C false z) (half C true z) e h).symm

theorem cover (x:Side C false)(y:Side C true)(z:HC N):
    (∀e,z.val.val e=true→fill C x y e=true) ↔ Sub (half C false z) x ∧ Sub (half C true z) y:=by
  constructor
  · intro h
    exact ⟨fun e he=>((at_false C x y e.val e.property) ▸ h e.val he),fun e he=>((at_true C x y e.val e.property) ▸ h e.val he)⟩
  · rintro ⟨l,r⟩ e he
    cases h:C e.val
    · rw [at_false C x y e h];exact l ⟨e,h⟩ he
    · rw [at_true C x y e h];exact r ⟨e,h⟩ he

theorem hard (x:Side C false)(y:Side C true):value root copy (fill C x y) .hard=
    ∑q:HC N,if x=half C false q ∧ y=half C true q then 1 else 0:=by
  let D:=loopless N
  let a:=fill C x y
  have read (e:CopyCuts.Edge N):raw a e.val.1 e.val.2=a e:=by simp [raw,of_decide_eq_true e.property]
  change PermissionFourPhysical.hardCount root copy (raw a)=_
  unfold PermissionFourPhysical.hardCount
  simp only [read]
  rw [Fintype.card_congr ((HCPermissions.model_fixed D root _ _).trans (HCPermissions.hard D root copy a))]
  let e:{c:HC N//c.val.val=a} ≃ {c:HC N//x=half C false c ∧ y=half C true c}:=Equiv.subtypeEquivRight (exact_ C x y)
  rw [Fintype.card_congr e,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

theorem soft (x:Side C false)(y:Side C true):value root copy (fill C x y) .soft=
    ∑q:HC N,if Sub (half C false q) x ∧ Sub (half C true q) y then 1 else 0:=by
  let D:=loopless N;let a:=fill C x y
  change Fintype.card (OrdinaryPermissions.model (HCPermissions.immutable D root (OrdinaryPermissions.bits
    (fun _=>true) (fun e j=>if j=copy then a e else true))))=_
  rw [HCPermissions.full_cube]
  let e:{c:HC N//∀i,c.val.val i=true→a i=true}≃{c:HC N//Sub (half C false c) x ∧ Sub (half C true c) y}:=
    Equiv.subtypeEquivRight (cover C x y)
  rw [Fintype.card_congr e,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

#print axioms exact_
#print axioms cover
#print axioms hard
#print axioms soft
end Paper7.PermissionZetaCounts

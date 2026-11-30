import Paper7.AlgebraPermissionZetaCounts

/-! Formal literal weights belong to the binary availability inputs.
Exchanging the actual verifier cycle sum with the Boolean input cube
gives a different polynomial from putting permissions on the candidate
cycle itself. Both identities use the immutable physical verifier. -/
namespace Paper7.PermissionInputEnumerator
open Finset CopyCuts HCSwitch HCPermissions OrdinaryPermissions HamiltonianWitness PermissionBalancedCut PermissionZetaCounts
open scoped Classical
variable {N K:ℕ}(root:Fin N)(copy:Fin K)
def eligible (z:HC N)(a:Edge N→Bool):Prop:=∀e,z.val.val e=true→a e=true

theorem numeric (a:Edge N→Bool):value root copy a .soft=∑q:HC N,if eligible q a then 1 else 0:=by
  change Fintype.card (model (immutable (loopless N) root (bits (fun _=>true) (fun e j=>if j=copy then a e else true))))=_
  rw [full_cube]
  let e:{c:HC N//∀i,c.val.val i=true→a i=true}≃{c:HC N//eligible c a}:=Equiv.subtypeEquivRight (fun _=>Iff.rfl)
  rw [Fintype.card_congr e,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

def crosses (z:HC N)(v:Edge N→Bool)(u:Edge N→Fin K→Bool):Prop:=
    ∀e,if z.val.val e then ∀i,u e i=true else v e=true

noncomputable def originals (v:Edge N→Bool)(u:Edge N→Fin K→Bool):
    model (immutable (loopless N) root (bits v u)) ≃ {z:HC N//crosses z v u}:=by
  let D:=loopless N
  refine (model_fixed D root v u).trans ((pinned _ _ _ _).trans ((cycles D root).subtypeEquiv ?_))
  intro f
  change (∀i,f.val (mark D root i)=wanted i → bits v u i=true) ↔ _
  constructor
  · intro live e;cases selected:f.val (HamiltonianPorts.mark D root e)
    · change (if f.val (HamiltonianPorts.mark D root e) then _ else _)
      rw [selected];exact live (.inl e) selected
    · change (if f.val (HamiltonianPorts.mark D root e) then _ else _)
      rw [selected];exact fun i=>live (.inr (e,i)) selected
  · intro live i used
    cases i with
    | inl e=>have h:=live e
             change f.val (HamiltonianPorts.mark D root e)=false at used
             change (if f.val (HamiltonianPorts.mark D root e) then _ else _) at h
             simpa only [used,Bool.false_eq_true,if_false] using h
    | inr p=>have h:=live p.1
             change f.val (HamiltonianPorts.mark D root p.1)=true at used
             change (if f.val (HamiltonianPorts.mark D root p.1) then _ else _) at h
             simp only [used,if_true] at h;exact h p.2

theorem all_permissions (v:Edge N→Bool)(u:Edge N→Fin K→Bool):
    Fintype.card (model (immutable (loopless N) root (bits v u)))=
      ∑z:HC N,∏e,if z.val.val e then (decide (∀j,u e j=true)).toNat else (v e).toNat:=by
  rw [Fintype.card_congr (originals root v u),Fintype.card_subtype]
  calc
    _=∑z:HC N,if crosses z v u then 1 else 0:=by rw [Finset.sum_boole,Nat.cast_id]
    _=_:=?_
  apply sum_congr rfl;intro z _
  by_cases yes:crosses z v u
  · rw [if_pos yes];symm;apply prod_eq_one;intro e _;have h:=yes e
    cases t:z.val.val e <;> simp_all
  · rw [if_neg yes];symm
    obtain ⟨e,no⟩:=not_forall.mp yes
    apply prod_eq_zero (mem_univ e);cases t:z.val.val e <;> simp_all

variable {R:Type} [CommSemiring R]
theorem local_sum (flag:Bool)(V:Bool→R):
    (∑b:Bool,if flag=true ∧ b=false then 0 else V b)=if flag then V true else V false+V true:=by
  have all:(univ:Finset Bool)={false,true}:=by decide
  cases flag <;> simp [all]

theorem factor (V:Edge N→Bool→R)(z:HC N)(a:Edge N→Bool):
    (if eligible z a then ∏e,V e (a e) else 0)=∏e,if z.val.val e=true ∧ a e=false then 0 else V e (a e):=by
  by_cases ok:eligible z a
  · rw [if_pos ok];apply prod_congr rfl;intro e _
    have no:¬(z.val.val e=true ∧ a e=false):=fun h=>Bool.noConfusion ((ok e h.1).symm.trans h.2)
    exact (if_neg no).symm
  · rw [if_neg ok];symm
    obtain ⟨e,v⟩:=not_forall.mp ok
    obtain ⟨on,no⟩:=Classical.not_imp.mp v
    exact prod_eq_zero (mem_univ e) (if_pos ⟨on,Bool.eq_false_iff.mpr no⟩)

theorem availability (V:Edge N→Bool→R):
    (∑a:Edge N→Bool,(value root copy a .soft:R)*∏e,V e (a e))=
    ∑z:HC N,∏e,if z.val.val e then V e true else V e false+V e true:=by
  simp only [numeric,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm];apply sum_congr rfl;intro z _
  let f(e:Edge N)(b:Bool):R:=if z.val.val e=true ∧ b=false then 0 else V e b
  calc
    _=∑a:Edge N→Bool,∏e,f e (a e):=sum_congr rfl (fun a _=>factor V z a)
    _=∏e,∑b:Bool,f e b:=(Fintype.prod_sum f).symm
    _=_:=prod_congr rfl (fun e _=>local_sum (z.val.val e) (V e))

#print axioms numeric
#print axioms originals
#print axioms all_permissions
#print axioms availability
end Paper7.PermissionInputEnumerator

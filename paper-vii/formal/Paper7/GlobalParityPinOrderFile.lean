import Paper7.GlobalParityPinPlanes

/-! The chronological pin planes are exactly all original gate blocks
under the declared compact pin enumeration. The original matrix-word
offset and the checked first-clone root are both retained. -/
namespace Paper7.GlobalParityPinOrderFile
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityPublicArcNames GlobalParityPermissionNumbers GlobalParityPinPlanes
open GlobalParityOrderedPermissions OrdinaryPermissions PermanentEncoding HCSwitch DefinitionalCNF
def linear (i:Fin a) (j:Fin b):Fin (a*b):=⟨i.val*b+j.val,by have:=Nat.mul_le_mul_right b i.isLt;rw [Nat.succ_mul] at this;have:=j.isLt;omega⟩
theorem splitGroups (f:Fin (a*b)→List X):
    (List.ofFn f).flatten=(List.ofFn (fun i:Fin a=>(List.ofFn (fun j:Fin b=>f (linear i j))).flatten)).flatten:=by
  rw [List.ofFn_mul f,List.flatten_flatten,List.map_ofFn];rfl
theorem ordinal (i:Fin (d+1)) (j:Fin d) (u:Fin (K+1)):
    (ids d K).symm (linear (linear i j) u)=pin (edge d i j) u:=by
  apply (ids d K).injective;rw [Equiv.apply_symm_apply];apply Fin.ext;rw [address,(edge_ i j).2.2];rfl
theorem columns (n:ℕ) (f:Fin n→List X) (g:ℕ→List X) (h:∀i:Fin n,f i=g i.val):
    (List.ofFn f).flatten=(List.range n).flatMap g:=by
  rw [List.ofFn_eq_map,←List.map_coe_finRange,List.flatMap_map]
  change (List.finRange n).flatMap f=(List.finRange n).flatMap _
  apply List.flatMap_congr;intro i _;exact h i
theorem order_ (m:ℕ→Bool) (d K n:ℕ) (g:Pin (Edge (loopless (d+1))) K→CNF ℕ)
    (eq:∀i:Fin (d+1),∀j:Fin d,∀s:Fin (K+1),g (pin (edge d i j) s)=spell m (d+1) K n i.val j.val s.val):
    flatten_ (ids d K) g=cells m (d+1) K n:=by
  rw [flatten_,splitGroups,splitGroups,cells];apply columns
  intro i;apply columns;intro j;apply columns;intro s
  rw [ordinal];exact eq i j s
theorem actual {V:Type} (u:V≃Fin n) (d K:ℕ) (mark:Pin (Edge (loopless (d+1))) K→V)
    (s:Pin (Edge (loopless (d+1))) K→Bool) (m:ℕ→Bool)
    (roots:∀p,(u (mark p)).val=(number d (arc p)).val)
    (sign:∀p,m (GlobalParityPermissionOffsets.offset p)=s p):
    rename (fun x=>(whole u d K x).val) (flatten_ (ids d K) (fun p=>gates (mark p) p (wanted p) (s p)))=cells m (d+1) K n:=by
  let N:=fun x=>(whole u d K x).val
  let g:=fun p=>rename N (gates (mark p) p (wanted p) (s p))
  have head:rename N (flatten_ (ids d K) (fun p=>gates (mark p) p (wanted p) (s p)))=flatten_ (ids d K) g:=by
    simp only [rename,flatten_,List.map_flatten,List.map_ofFn,Function.comp_def];rfl
  rw [head];apply order_;intro i j a
  let e:=edge d i j;let p:=pin e a
  have target_:(u (mark p)).val=i.val*d+j.val:=by rw [roots,GlobalParityPermissionNumbers.target,(edge_ i j).2.2]
  have pin_:(whole u d K (.inr p)).val=n+(i.val*d+j.val)*(K+1)+a.val:=by rw [fresh_,(edge_ i j).2.2]
  have m_:(s p)=m ((i.val*(d+1)+col i.val j.val)*(K+1)+a.val):=by
    rw [←sign,cell];rfl
  change [[((whole u d K (.inr p)).val,s p)],[((u (mark p)).val,!wanted p),((whole u d K (.inr p)).val,true)]]=_
  rw [target_,pin_,m_,direction];unfold spell
  have compare:(!(decide (0<a.val)))=decide (a.val=0):=by by_cases z:a.val=0 <;>simp [z,show (0<a.val)↔a.val≠0 from Nat.pos_iff_ne_zero]
  rw [compare];rfl
#print axioms actual
end Paper7.GlobalParityPinOrderFile


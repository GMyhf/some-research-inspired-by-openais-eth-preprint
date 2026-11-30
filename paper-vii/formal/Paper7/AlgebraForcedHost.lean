import Paper7.AlgebraNativeNetwork
import Paper7.AlgebraClassFilling

/-! Each new padding commodity is literally an ordinary forced
positive unary clause on a fresh Boolean variable. Its variable and
clause rows have distinct owners; its two half-wires go to their
one new subdivision equality column. -/

namespace Paper7.SourceHost

open NativeNetwork SourceFilling Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R:Type} [CommRing R]

noncomputable def disjoint (L D:Net R) : Net R where
  E:=L.E ⊕ D.E
  V:=L.V ⊕ D.V
  W:=L.W ⊕ D.W
  eFinite:=inferInstance
  vFinite:=inferInstance
  wFinite:=inferInstance
  left:=Sum.map L.left D.left
  right:=Sum.map L.right D.right
  lval v x:=Sum.elim (fun v=>L.lval v (x ∘ Sum.inl)) (fun v=>D.lval v (x ∘ Sum.inr)) v
  rval v x:=Sum.elim (fun v=>L.rval v (x ∘ Sum.inl)) (fun v=>D.rval v (x ∘ Sum.inr)) v
  llocal v x y h:=by
    rcases v with v|v
    · apply L.llocal;intro e he;exact h (.inl e) (congrArg Sum.inl he)
    · apply D.llocal;intro e he;exact h (.inr e) (congrArg Sum.inr he)
  rlocal w x y h:=by
    rcases w with w|w
    · apply L.rlocal;intro e he;exact h (.inl e) (congrArg Sum.inl he)
    · apply D.rlocal;intro e he;exact h (.inr e) (congrArg Sum.inr he)

theorem disjoint_value (L D:Net R) : contraction (disjoint L D)=contraction L*contraction D := by
  letI : DecidableEq (L.E ⊕ D.E):=fun _ _=>Classical.propDecidable _
  let eq:=Equiv.sumArrowEquivProdArrow L.E D.E Bool
  unfold contraction
  change (∑x:(L.E ⊕ D.E)→Bool,(∏v:L.V⊕D.V,Sum.elim (fun v=>L.lval v (x ∘ Sum.inl)) (fun w=>D.lval w (x ∘ Sum.inr)) v)*
    ∏v:L.W⊕D.W,Sum.elim (fun v=>L.rval v (x ∘ Sum.inl)) (fun w=>D.rval w (x ∘ Sum.inr)) v)=_
  simp_rw [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [←eq.symm.sum_comp,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl;intro x _
  rw [mul_sum];apply sum_congr rfl;intro y _
  change ((∏v,L.lval v x)*(∏w,D.lval w y))*((∏v,L.rval v x)*(∏w,D.rval w y))=_
  ring

noncomputable def forced (R U:Type) [CommRing R] [Fintype U] : Net R where
  E:=U×Bool
  V:=U×Bool
  W:=U
  eFinite:=inferInstance
  vFinite:=inferInstance
  wFinite:=inferInstance
  left:=id
  right:=Prod.fst
  lval v x:=if v.2 then (if x v then 1 else 0) else 1
  rval v x:=if x (v,false)=x (v,true) then 1 else 0
  llocal v x y h:=by rw [h v rfl]
  rlocal v x y h:=by rw [h (v,false) rfl,h (v,true) rfl]

theorem forced_value (U:Type) [Fintype U] : contraction (forced R U)=1 := by
  classical
  letI : DecidableEq (U×Bool):=fun _ _=>Classical.propDecidable _
  let z:U×Bool→Bool:=fun _=>true
  unfold contraction
  change (∑x:U×Bool→Bool,(∏v,(forced R U).lval v x)*∏v,(forced R U).rval v x)=1
  rw [sum_eq_single z]
  · simp [forced,z]
  · intro x _ ne
    obtain ⟨v,hv⟩:∃v:U×Bool,x v=false := by
      have h : ¬∀v,x v=true :=fun all=>ne (funext all)
      obtain ⟨v,hv⟩:=Classical.not_forall.mp h
      exact ⟨v,by cases e:x v <;> simp_all⟩
    rcases v with ⟨v,b⟩
    have left (off:x (v,true)=false) : (∏w,(forced R U).lval w x)=0 :=
      prod_eq_zero (mem_univ (v,true)) (by simp [forced,off])
    by_cases h:x (v,true)=false
    · rw [left h,zero_mul]
    · cases b
      · have right : (∏w,(forced R U).rval w x)=0 :=
          prod_eq_zero (mem_univ v) (by simp [forced,hv,Ne.symm h])
        rw [right,mul_zero]
      · exact (h hv).elim
  · simp

theorem padded_value (N:Net R) (U:Type) [Fintype U] : contraction (disjoint N (forced R U))=contraction N := by
  rw [disjoint_value,forced_value,mul_one]

#print axioms disjoint_value
#print axioms forced_value
#print axioms padded_value

end Paper7.SourceHost

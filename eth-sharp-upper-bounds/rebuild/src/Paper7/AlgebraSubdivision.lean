import Paper7.AlgebraClauseHost

/-! Contracting every new two-port equality column recovers exactly
the original (unsubdivided) tensor sum, including disconnected graphs
and loops. Hence all added forced units preserve the original sum. -/

namespace Paper7.SourceHost

open NativeNetwork Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R V U W:Type} [CommRing R] [Fintype U] [Fintype V]

def twoSides (U:Type) : (U×Bool→Bool) ≃ (U→Bool)×(U→Bool) where
  toFun x:=(fun u=>x (u,false),fun u=>x (u,true))
  invFun q e:=if e.2 then q.2 e.1 else q.1 e.1
  left_inv x:=by funext ⟨u,b⟩;cases b <;> rfl
  right_inv q:=by rfl

noncomputable def original (owner:U×Bool→V) (T:(v:V)→({e:U×Bool // owner e=v}→Bool)→R) :=
  ∑x:U→Bool,∏v:V,T v (fun e=>x e.val.1)

theorem subdivision (owner:U×Bool→V) (T:(v:V)→({e:U×Bool // owner e=v}→Bool)→R) :
    contraction (subdivide owner T)=original owner T := by
  classical
  letI : DecidableEq (U×Bool):=fun _ _=>Classical.propDecidable _
  unfold contraction
  change (∑x:U×Bool→Bool,(∏v,(subdivide owner T).lval v x)*∏u:U,if x (u,false)=x (u,true) then (1:R) else 0)=_
  rw [←(twoSides U).symm.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro x _
  rw [sum_eq_single x]
  · have he:(twoSides U).symm (x,x)=fun e=>x e.1:=by funext ⟨u,b⟩;cases b <;> rfl
    simp [he,subdivide,ofTables]
  · intro y _ hy
    obtain ⟨u,hu⟩:∃u,x u≠y u := by by_contra! q;exact hy (funext q).symm
    have hz : (∏v:U,if ((twoSides U).symm (x,y)) (v,false)=((twoSides U).symm (x,y)) (v,true) then (1:R) else 0)=0 :=
      prod_eq_zero (mem_univ u) (if_neg hu)
    rw [hz,mul_zero]
  · simp

theorem preserve_original [Fintype W] [DecidableEq W] (owner:U×Bool→V) (l:V→W) (d:U→W)
    (H:ℕ) (T:(v:V)→({e:U×Bool // owner e=v}→Bool)→R) :
    contraction (combined owner l d H T)=original owner T := by rw [same_count,subdivision]

#print axioms subdivision
#print axioms preserve_original

end Paper7.SourceHost

import Paper7.NativeBarrierObserved
import Paper7.AlgebraCanonicalEntries

/-! The unchanged P5 raw representative program is placed in the
distinguished column. One selected one-bit per pair removes all signs. -/
namespace Paper7.NativeBarrierP5
open NativeBarrier NativeBarrierHost NativeBarrierSeats NativeNetwork NativePackets NativeCauchy CanonicalLift
open Filtered SourceSeats MeshRatio AlgebraCapacity
open scoped BigOperators
attribute [local instance] Classical.propDecidable
abbrev Ports (h:ℕ):=(Fin h×Bool)⊕(Fin h×Bool)
def rawTable (R:Type) [CommRing R] (h b:ℕ) (x:Ports h→Bool):R:=
  raw h b (fun j=>(x (.inl (j,false)),x (.inl (j,true)))) (fun j=>(x (.inr (j,false)),x (.inr (j,true))))
def paired (h:ℕ) (i j:Fin (q h)):Ports h→Bool:=
  Sum.elim (fun z=>if z.2 then bits h i z.1 else !(bits h i z.1))
    (fun z=>if z.2 then bits h j z.1 else !(bits h j z.1))

theorem same_raw (R:Type) [CommRing R] (h b:ℕ) (i j:Fin (q h)):
    rawTable R h b (paired h i j)=selectedMatrix R h b i j:=rfl

theorem paired_sign (R:Type) [CommRing R] (h:ℕ) (i j:Fin (q h)):
    (∏z:Ports h,if paired h i j z then (-1:R) else 1)=1:=by
  rw [Fintype.prod_sum_type]
  have side (u:Fin (q h)):
      (∏z:Fin h×Bool,if (if z.2 then bits h u z.1 else !(bits h u z.1)) then (-1:R) else 1)=(-1:R)^h:=by
    rw [Fintype.prod_prod_type]
    have pair (v:Fin h):
        (∏s:Bool,if (if s then bits h u v else !(bits h u v)) then (-1:R) else 1)=-1:=by
      cases bits h u v <;> simp [Fintype.univ_bool]
    simp only [pair,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change (∏z:Fin h×Bool,if (if z.2 then bits h i z.1 else !(bits h i z.1)) then (-1:R) else 1)*
    (∏z:Fin h×Bool,if (if z.2 then bits h j z.1 else !(bits h j z.1)) then (-1:R) else 1)=1
  rw [side,side,←mul_pow]
  simp

variable {R K:Type} [CommRing R] [Field K] {h k r b:ℕ}
variable (γ:Word (k+1) r) (copies:Ports h↪Fin b) (base:ℕ)
noncomputable def observed:Matrix (Fin (q h)) (Fin (q h)) R:=fun i j=>
  let F:=packing γ copies (paired h i j) (rawTable R h base)
  deformation F.P (leftValue F) (rightValue F) (weights F.P (prev (k+1)) 0)

theorem actual_table (φ:TruncatedProbeMenu.Base→+*R):
    observed γ copies base=selectedMatrix R h base:=by
  ext i j
  change deformation _ _ _ _=_
  rw [NativeBarrierHost.completed γ copies (paired h i j) (rawTable R h base) φ,paired_sign,mul_one]
  rfl

theorem actual_smith (φ:TruncatedProbeMenu.Base→+*R) (res:R→+*K) (two:(2:K)=0)
    (detect:∀x,res x≠0→IsUnit x):
    ∃t:RectSmith (observed (R:=R) γ copies base),∃e:Fin t.k≃Fin (q h),
      ∀i,t.weight i=if (e i).val=0 then (2:R)^beta h base else -(2:R)^creation h base:=by
  rw [actual_table γ copies base φ]
  exact selected_smith res two detect h base

theorem actual_rank {p:ℕ} (w:CoefficientWord R K p) (φ:TruncatedProbeMenu.Base→+*R):
    IsLeast {z|Factors (observed (R:=R) γ copies base) z} (width h base p):=by
  rw [actual_table γ copies base φ]
  exact coefficient_rank w h base

end Paper7.NativeBarrierP5
#print axioms Paper7.NativeBarrierP5.actual_table
#print axioms Paper7.NativeBarrierP5.actual_smith
#print axioms Paper7.NativeBarrierP5.actual_rank

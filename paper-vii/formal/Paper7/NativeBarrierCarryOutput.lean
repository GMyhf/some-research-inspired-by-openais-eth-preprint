import Paper7.NativeBarrierCarrySum

namespace Paper7.NativeBarrierCarry
open Finset
open scoped BigOperators
variable {R:Type} [CommRing R]
noncomputable def output (a:R):State R→ₗ[R]R where
  toFun s:=∑c:Bool,(s (c,false)+a*s (c,true))
  map_add' x y:=by simp [Fintype.univ_bool];ring
  map_smul' c x:=by simp [Fintype.univ_bool,smul_eq_mul];ring

theorem output_point (a lower:R) (c:Bool):output a (point c lower)=1+a*lower:=by
  cases c <;> simp [output,point,Fintype.univ_bool]

theorem output_run (n:ℕ) (a:R) (w:Fin n→Bool×Bool→R):
    output a (run n w)=∑x:Fin n→Bool×Bool,mass n w x*(1+a*((follow n x).lower:R)):=by
  rw [run_eq,aggregate,map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_smul,output_point,smul_eq_mul]

def pairing (n:ℕ):(Fin n→Bool×Bool)≃(NativeBarrier.Ports n→Bool) where
  toFun:=assignment
  invFun x i:=(x (.inl i),x (.inr i))
  left_inv x:=by funext i; rfl
  right_inv x:=by funext i; cases i <;> rfl

theorem product_pair (n:ℕ) (ω:NativeBarrier.Ports n→Bool→R) (x:Fin n→Bool×Bool):
    (∏i:NativeBarrier.Ports n,ω i (assignment x i))=
      mass n (fun i xy=>ω (.inl i) xy.1*ω (.inr i) xy.2) x:=by
  rw [Fintype.prod_sum_type,←prod_mul_distrib]
  rfl

theorem weighted_table (n:ℕ) (ω:NativeBarrier.Ports n→Bool→R):
    (∑x:NativeBarrier.Ports n→Bool,NativeBarrier.table R n x*∏i,ω i (x i))=
      output (CanonicalLift.a n:R)
        (run n (fun i xy=>ω (.inl i) xy.1*ω (.inr i) xy.2)):=by
  rw [←(pairing n).sum_comp,output_run]
  apply sum_congr rfl
  intro x _
  change NativeBarrier.table R n (assignment x)*(∏i,ω i (assignment x i))=_
  rw [product_pair,NativeBarrier.table,source_entry]
  push_cast
  ring

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.output_run
#print axioms Paper7.NativeBarrierCarry.weighted_table

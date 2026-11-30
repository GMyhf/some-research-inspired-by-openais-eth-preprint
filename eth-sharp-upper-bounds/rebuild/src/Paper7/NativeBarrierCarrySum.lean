import Paper7.NativeBarrierCarryMatrix

/-! The forward four-register machine sums the original assignments exactly. -/
namespace Paper7.NativeBarrierCarry
open Finset Matrix
open scoped BigOperators Matrix
variable {R:Type} [CommRing R]
noncomputable def mass (n:ℕ) (w:Fin n→Bool×Bool→R) (x:Fin n→Bool×Bool):R:=∏i,w i (x i)
noncomputable def aggregate (n:ℕ) (w:Fin n→Bool×Bool→R):State R:=
  ∑x:Fin n→Bool×Bool,mass n w x • point (follow n x).carry ((follow n x).lower:R)

theorem mass_snoc (n:ℕ) (w:Fin (n+1)→Bool×Bool→R) (x:Fin n→Bool×Bool) (hi:Bool×Bool):
    mass (n+1) w (Fin.snoc x hi)=mass n (fun i=>w i.castSucc) x*w (Fin.last n) hi:=by
  rw [mass,Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  rfl

theorem aggregate_succ (n:ℕ) (w:Fin (n+1)→Bool×Bool→R):
    aggregate (n+1) w=
      ∑x:Fin n→Bool×Bool,∑hi:Bool×Bool,
        (mass n (fun i=>w i.castSucc) x*w (Fin.last n) hi) •
          point (next (follow n x).carry hi.1 hi.2)
            (((follow n x).lower:R)+(2^n:R)*(digit (follow n x).carry hi.1 hi.2:ℕ)):=by
  unfold aggregate
  rw [←(Fin.snocEquiv (fun _:Fin (n+1)=>Bool×Bool)).sum_comp,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro hi _
  change mass (n+1) w (Fin.snoc x hi) • point (follow (n+1) (Fin.snoc x hi)).carry
    ((follow (n+1) (Fin.snoc x hi)).lower:R)=_
  rw [mass_snoc]
  simp only [follow,Fin.snoc_castSucc,Fin.snoc_last,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem run_eq (n:ℕ) (w:Fin n→Bool×Bool→R):run n w=aggregate n w:=by
  induction n with
  | zero=>simp [run,aggregate,mass,follow,initial]
  | succ n ih=>
    rw [run,ih,aggregate,Matrix.mulVec_sum,aggregate_succ]
    apply sum_congr rfl
    intro x _
    rw [Matrix.mulVec_smul,step_point,smul_sum]
    apply sum_congr rfl
    intro hi _
    rw [smul_smul]

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.run_eq

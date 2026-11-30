import Paper7.AlgebraPermissionPairLayout

/-! The block circuit and the legal quotient schedule implement the same
pair table. On the whole canonical sender box the phase count is exactly
the number of digit blocks, with every quotient exponent at most 2^u−1. -/
namespace Paper7.PermissionPairStages
open FinitePrecision PermissionBudget PermissionDigits PermissionPairCircuit PermissionPairPacking
variable {U:Type} {k r u w:ℕ}
abbrev Domain (r:ℕ):=Box (fun _:Unit=>2^r)
def read (x:Domain r) (y:U→Bool):Fin r⊕U→Bool:=Sum.elim (fun i=>(x ()).val.testBit i.val) y

theorem read_word (hu:0<u) (y:U→Bool) (i:Fin r⊕U):
    Staged (fun _:Unit=>2^r) (capsFor (blocks r u) u) w (fun x=>((read x y i).toNat:Word w)):=by
  cases i with
  | inl j=>exact all_literals hu j w
  | inr j=>simpa only [read,Sum.elim_inr,Int.cast_natCast] using Staged.constant (side:=fun _:Unit=>2^r) (capsFor (blocks r u) u) w ((y j).toNat:ℤ)

theorem factor (hu:0<u) (d:Bool) (i j:Fin r⊕U) (y:U→Bool):
    Staged (fun _:Unit=>2^r) (capsFor (blocks r u) u) w (fun x=>(value d (read x y i) (read x y j):Word w)):=by
  let x:=fun z:Domain r=>((read z y i).toNat:Word w)
  let t:=fun z:Domain r=>((read z y j).toNat:Word w)
  have hx:=read_word (w:=w) hu y i;have ht:=read_word (w:=w) hu y j
  change Staged _ _ _ x at hx;change Staged _ _ _ t at ht
  cases d with
  | false=>simpa only [value,Bool.false_eq_true,if_false,Nat.cast_add,x,t] using hx.add ht
  | true=>
    have h:= (hx.add ht).sub (hx.mul ht)
    convert h using 1
    funext z;dsimp [x,t];cases read z y i <;> cases read z y j <;> simp [value]

theorem table (layout:Inputs k→Fin r⊕U) (hu:0<u) (d:Bool) (y:U→Bool):
    Staged (fun _:Unit=>2^r) (capsFor (blocks r u) u) w (fun x=>
      ((∏i,value d (read x y (layout (.inl i))) (read x y (layout (.inr i)))):ℕ):Domain r→Word w):=by
  let v (i:Fin k) (x:Domain r):ℕ:=value d (read x y (layout (.inl i))) (read x y (layout (.inr i)))
  have prod (T:Finset (Fin k)):Staged (fun _:Unit=>2^r) (capsFor (blocks r u) u) w (fun x=>((∏i∈T,v i x):ℕ):Domain r→Word w):=by
    induction T using Finset.induction_on with
    | empty=>simpa only [Finset.prod_empty,Nat.cast_one,Int.cast_one] using Staged.constant (side:=fun _:Unit=>2^r) (capsFor (blocks r u) u) w 1
    | @insert a T ha ih=>
      have h:= (factor (w:=w) hu d (layout (.inl a)) (layout (.inr a)) y).mul ih
      simpa only [Finset.prod_insert ha,Nat.cast_mul,v] using h
  exact prod Finset.univ

theorem schedule (r u:ℕ):(capsFor (blocks r u) u).length=blocks r u ∧
    ∀a∈capsFor (blocks r u) u,a=2^u-1:=by
  constructor
  · simp [capsFor]
  · intro a ha;simpa [capsFor,blockPrice] using (List.eq_of_mem_replicate ha)

#print axioms table
#print axioms schedule
end Paper7.PermissionPairStages

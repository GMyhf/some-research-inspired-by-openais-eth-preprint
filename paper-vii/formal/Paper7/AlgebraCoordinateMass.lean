import Paper7.AlgebraPhysicalCells

/-! Exact single-coordinate marginals of full source words, and the
actual physical port bounds on each of the two original layouts. -/

namespace Paper7.CoordinateMass
open Finset HeavyWords SourceUnions CellOwnership PhysicalCells NativeNetwork HCPermissions PinOwners
open DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula
open scoped Classical BigOperators
variable {u N K:ℕ} {A E:Type} [Fintype A] [DecidableEq A] [Fintype E]

theorem word_fiber (i:Fin (u+1)) (a:A):Fintype.card {w:Word u A // w i=a}=Fintype.card A^u:=by
  let eq:{w:Word u A // w i=a}≃(Fin u→A):=
    {toFun:=fun w=>i.removeNth w.val
     invFun:=fun f=>⟨i.insertNth a f,by simp⟩
     left_inv:=fun w=>Subtype.ext ((congrArg (fun x=>i.insertNth x (i.removeNth w.val)) w.property.symm).trans (Fin.insertNth_self_removeNth i w.val))
     right_inv:=fun f=>Fin.removeNth_insertNth ..}
  rw [Fintype.card_congr eq,Fintype.card_fun,Fintype.card_fin]

theorem coordinate [Nonempty A] (word:E→Word u A) (c:ℕ) (mass:∀w,Fintype.card A^(u+1)*size word w≤c)
    (i:Fin (u+1)) (a:A):Fintype.card A*size (fun e=>word e i) a≤c:=by
  let D:={w:Word u A // w i=a}
  let inj:{e:E //word e i=a} ↪ Σw:D,{e:E //word e=w.val}:=
    {toFun:=fun p=>⟨⟨word p.val,p.property⟩,⟨p.val,rfl⟩⟩
     inj':=fun p q eq=>Subtype.ext (congrArg (fun z:Σw:D,{e:E //word e=w.val}=>z.2.val) eq)}
  have card:=Fintype.card_le_of_embedding inj
  rw [Fintype.card_sigma] at card
  have small:=Nat.mul_le_mul_left (Fintype.card A^(u+1)) card
  rw [mul_sum] at small
  have upper:=sum_le_sum (s:=univ) (fun (w:D) _=>mass w.val)
  have bound:=small.trans upper
  have sz:Fintype.card D=Fintype.card A^u:=word_fiber i a
  rw [sum_const,card_univ,nsmul_eq_mul,sz,pow_succ,Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound (pow_pos Fintype.card_pos _)

variable (root:Fin N) (s:HCPermissions.P (K:=K) (HCSwitch.loopless N)→Bool)
theorem main_group (cell:Position (PhysicalCells.F root s)→Word u A×Word u A) [Nonempty A]
    (printed:∀w z,(Fintype.card A^(u+1))^2*size cell (w,z)≤2*lengthSum (PhysicalCells.F root s))
    (i:Fin (u+1)) (a:A):Fintype.card A*size (fun p=>(cell (inPos root s p)).1 i) a≤2*lengthSum (PhysicalCells.F root s):=by
  let word:=fun p=>(cell (inPos root s p)).1
  have c:Fintype.card (Word u A)=Fintype.card A^(u+1):=by simp [Word]
  apply coordinate word _ _ i a
  intro w;have h:=marginal (inPos root s) cell word (fun _=>rfl) _ (fun v z=>by rw [c];exact printed v z) w
  rwa [c] at h

noncomputable def net {R:Type} [CommRing R]:
    Net R:=SourceHost.subdivide (sideOwner (PhysicalCells.F root s)) (physicalTable (PhysicalCells.F root s) (fun _ _=>1))

theorem appendix_group {R:Type} [CommRing R] {a B d:ℕ}
    (P:Packing (net (R:=R) root s) a B) (O:Ownership P d 64) (pad:Padding P O) (v:Fin 64):
    64*size (fun p=>O.rg ((net root s).left (inWire root s p))) v≤3*(2*lengthSum (PhysicalCells.F root s)):=by
  have h:=group_cap (net root s) P O pad (inWire root s) v
  change 64*size _ v≤3*Fintype.card (Position (PhysicalCells.F root s)×Bool) at h
  rw [Fintype.card_prod,Fintype.card_bool,positions] at h
  simpa only [Nat.mul_comm (lengthSum _) 2] using h

#print axioms word_fiber
#print axioms coordinate
#print axioms main_group
#print axioms appendix_group
end Paper7.CoordinateMass

import Paper7.AlgebraPermissionReceiverPromise

/-! Sharpness on the actual attained set. Each freely selected column is a
realizable precision layer of the computed stage order, and we recover its
nonzero diagonal by the induced word-linear Smith change. -/
namespace Paper7.ReceiverPromiseSharp
open Finset FinitePrecision PromisePrecision Filtered ReceiverPromise
variable {I S Y:Type} [Fintype S] [DecidableEq S] {raw:I→S→ℤ} {L:List ℕ} {p:ℕ}
variable (c:Coordinates (scheduleOrder raw L).toSubmodule)
noncomputable def weight (i:Active c p):Word p:=((2^(c.depth i.val):ℕ):Word p)
noncomputable def witness (i:Active c p):S→Word p:=
  wordMap c.change.symm.toLinearMap p (Pi.single i.val (weight c i))

omit [Fintype S] in
theorem scaled (i:Active c p):coeff c (witness c i)=Pi.single i.val (weight c i):=
  word_inverse c.change.symm p _

omit [Fintype S] [DecidableEq S] in
theorem value (i:Active c p):(weight c i).val=2^(c.depth i.val):=
  ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide:1<2) i.property)

omit [Fintype S] in
theorem legal (i:Active c p):Program raw L p (witness c i):=by
  apply (program_coordinate_test raw L p _ c).mpr
  intro j
  change 2^(min _ _)∣(coeff c (witness c i) j).val
  rw [scaled]
  by_cases e:j=i.val
  · subst j;rw [Pi.single_eq_same,value,min_eq_left i.property.le]
  · rw [Pi.single_eq_of_ne e,ZMod.val_zero];exact dvd_zero _

theorem upper (F:S→Y→Word p) (h:∀y,Program raw L p (fun s=>F s y)):
    Factors F (Fintype.card (Active c p)):=by
  let e:=(Fintype.equivFin (Active c p)).symm
  refine ⟨fun x i=>row c (e i).val x,fun i y=>coeff c (fun s=>F s y) (e i).val,?_⟩
  funext x y
  rw [Matrix.mul_apply]
  exact (expand c (fun s=>F s y) (h y) x).trans
    (Equiv.sum_comp e (fun i:Active c p=>row c i.val x*coeff c (fun s=>F s y) i.val)).symm

theorem lower (hp:0<p) {d:ℕ} (narrow:Factors (fun (x:S) (i:Active c p)=>witness c i x) d):
    Fintype.card (Active c p)≤d:=by
  classical
  let T:=Active c p
  let e:=(Fintype.equivFin T).symm
  let w:Fin (Fintype.card T)→Word p:=fun i=>weight c (e i)
  let R:=Word p
  letI:IsPrincipalIdealRing R:=IsPrincipalIdealRing.of_surjective (Int.castRingHom R) ZMod.intCast_surjective
  have least:=diagonal_least (AlgebraCapacity.binaryReduction p hp) (NormalBarrier.IPPrecision.residue_units p hp) w
  have hw (j):w j≠0:=by
    intro h
    have hh:=congrArg ZMod.val h
    change (weight c (e j)).val=(0:Word p).val at hh
    rw [value,ZMod.val_zero] at hh
    exact Nat.ne_of_gt (Nat.two_pow_pos _) hh
  have hc:Nat.card {j//w j≠0}=Fintype.card T:=by simp [Nat.card_eq_fintype_card,hw]
  rw [hc] at least
  apply least.2
  obtain ⟨A,B,equal⟩:=narrow
  let U:=wordMap c.change.toLinearMap p
  refine ⟨fun i t=>U (fun s=>A s t) (e i).val,fun t j=>B t (e j),?_⟩
  ext i j
  have col:witness c (e j)=∑t:Fin d,B t (e j) • (fun s:S=>A s t):=by
    funext s
    have eq_:=congrFun (congrFun equal s) (e j)
    simpa only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using eq_
  have change_:=congrArg U col
  change coeff c (witness c (e j))=U _ at change_
  rw [scaled,map_sum] at change_
  simp only [map_smul] at change_
  have at_:=congrFun change_ (e i).val
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at at_
  have target:Matrix.diagonal w i j=((Pi.single (e j).val (weight c (e j))):S→Word p) (e i).val:=by
    by_cases q:i=j
    · subst j;simp [w]
    · have ne:(e i).val≠(e j).val:=fun h=>q (e.injective (Subtype.ext h))
      rw [Matrix.diagonal_apply_ne w q,Pi.single_eq_of_ne ne]
  rw [target,at_,Matrix.mul_apply]
  exact sum_congr rfl (fun t _=>mul_comm _ _)

theorem attained (hp:0<p):
    (∀i:Active c p,Program raw L p (witness c i)) ∧
      IsLeast {d|Factors (fun (s:S) (i:Active c p)=>witness c i s) d} (Fintype.card (Active c p)):=by
  exact ⟨legal c,upper c _ (legal c),fun _ hf=>lower c hp hf⟩

#print axioms legal
#print axioms lower
#print axioms attained
end Paper7.ReceiverPromiseSharp

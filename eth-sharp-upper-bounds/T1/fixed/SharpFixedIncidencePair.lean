import SharpFixedIncidenceBank
namespace SharpETH.Fixed.Incidence
variable {L E : ℕ}

def tagAt (xs : List (Occurrence L E)) (i : Fin (packed [] xs).length) : Fin E × Bool :=
  (right xs i, half xs i)

theorem paired_bijective (xs : List (Occurrence L E))
    (two : ∀ w : Fin E, (xs.map Prod.snd).count w=2) :
    Function.Bijective (tagAt xs) := by
  let ys := (packed [] xs).map Prod.snd
  have count (p : Fin E × Bool) : ys.count p=1 := one_each xs p.1 p.2 (two p.1)
  have beExt (u v : BEq (Fin E × Bool)) (h : @BEq.beq _ u = @BEq.beq _ v) : u=v := by
    cases u
    cases v
    cases h
    rfl
  have cmp : (instBEqProd : BEq (Fin E × Bool)) = instBEqOfDecidableEq := by
    apply beExt
    funext a b
    apply Bool.eq_iff_iff.mpr
    exact (@beq_iff_eq _ instBEqProd _ a b).trans
      (@beq_iff_eq _ (instBEqOfDecidableEq : BEq (Fin E × Bool)) _ a b).symm
  have nd : ys.Nodup := List.nodup_iff_count_le_one.mpr fun p=> by
    rw [← cmp]
    exact (count p).le
  have len : ys.length=(packed [] xs).length := by simp [ys]
  let f : Fin (packed [] xs).length → Fin ys.length := fun i=>⟨i.val,len.symm ▸ i.isLt⟩
  have at_ (i : Fin (packed [] xs).length) : ys.get (f i)=tagAt xs i := by
    simp [ys,f,tagAt,right,half]
  constructor
  · intro i j h
    have eq : ys.get (f i) = ys.get (f j) := by rw [at_,at_,h]
    have hfin : f i = f j := (List.nodup_iff_injective_get.mp nd) eq
    exact Fin.ext (congrArg (fun j : Fin ys.length=>j.val) hfin)
  · intro p
    have mem : p ∈ ys := List.count_pos_iff.mp (by rw [count]; decide)
    obtain ⟨j,hj,hit⟩ := List.mem_iff_getElem.mp mem
    let i : Fin (packed [] xs).length := ⟨j,len ▸ hj⟩
    refine ⟨i,?_⟩
    rw [←at_]
    exact hit

noncomputable def physicalOrder (xs : List (Occurrence L E))
    (two : ∀ w : Fin E, (xs.map Prod.snd).count w=2) :
    Fin (packed [] xs).length ≃ Fin E × Bool :=
  Equiv.ofBijective _ (paired_bijective xs two)

theorem right_is_exact_pair (xs : List (Occurrence L E))
    (two : ∀ w : Fin E, (xs.map Prod.snd).count w=2) (i : Fin (packed [] xs).length) (w : Fin E) :
    right xs i=w ↔ i=(physicalOrder xs two).symm (w,false) ∨
        i=(physicalOrder xs two).symm (w,true) := by
  have app (j : Fin (packed [] xs).length) : (physicalOrder xs two) j = (right xs j,half xs j) := rfl
  constructor
  · intro h
    cases he : half xs i
    · left
      apply (physicalOrder xs two).injective
      rw [app,Equiv.apply_symm_apply,h,he]
    · right
      apply (physicalOrder xs two).injective
      rw [app,Equiv.apply_symm_apply,h,he]
  · rintro (h|h)
    · have z := congrArg (physicalOrder xs two) h
      rw [app,Equiv.apply_symm_apply] at z
      exact congrArg Prod.fst z
    · have z := congrArg (physicalOrder xs two) h
      rw [app,Equiv.apply_symm_apply] at z
      exact congrArg Prod.fst z

#print axioms paired_bijective
#print axioms right_is_exact_pair
end SharpETH.Fixed.Incidence



import Paper7.CircuitEncodingSolve
import Paper7.CircuitOracleCompactDenseCircuit

namespace Paper7.CircuitLanguages.Relativized.CompactPad
open CircuitEncoding.Code FiniteThreshold Gates CompactWords

theorem field_of_list (xs : List Bool):field xs.length (CircuitEncoding.Code.value xs)=xs:=by
  let b:Fin xs.length→Bool:=xs.get
  have exact_:List.ofFn b=xs:=List.ofFn_get xs
  have number_:CircuitEncoding.Code.value xs=number b:=by
    calc CircuitEncoding.Code.value xs=CircuitEncoding.Code.value (List.ofFn b):=congrArg _ exact_.symm
         _=number b:=value_ofFn _ _
  rw [number_]
  change List.ofFn (digits xs.length (number b))=xs
  apply Eq.trans _ exact_
  apply congrArg List.ofFn
  exact number_injective _ (number_digits _ _ (number_lt b))

theorem shifted (v u w : ℕ) (fit:v<2^(u+1)) (le:u≤w):field (u+1) v++List.replicate (w-u) false=field (w+1) (v*2^(w-u)):=by
  let bs:=field (u+1) v++List.replicate (w-u) false
  have length_:bs.length=w+1:=by simp only [bs,List.length_append,field_length,List.length_replicate];omega
  have value_:CircuitEncoding.Code.value bs=v*2^(w-u):=by
    rw [show bs=field (u+1) v++List.replicate (w-u) false from rfl,value_append,zeroes,List.length_replicate,add_zero,
      show CircuitEncoding.Code.value (field (u+1) v)=v from (value_ofFn _ _).trans (number_digits _ _ fit)]
  have eq:=field_of_list bs
  rw [length_,value_] at eq
  exact eq.symm

theorem count_fits (c : Circuit w) (A : Word→Bool):Nat.card (Coordinates.Accept c A)<2^(w+1):=by
  classical
  have le:Nat.card (Coordinates.Accept c A)≤Nat.card (Fin w→Bool):=Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_fun,Nat.card_fin,show Nat.card Bool=2 from by rw [Nat.card_eq_fintype_card,Fintype.card_bool]] at le
  rw [pow_succ];have pos:=Nat.two_pow_pos w;omega

theorem full_field (c : Circuit w) (A : Word→Bool):field ((names c).length+1) (Nat.card (Coordinates.Accept (dense c) A))++
    List.replicate (w-(names c).length) false=field (w+1) (Nat.card (Coordinates.Accept c A)):=by
  rw [count c A];exact shifted _ _ _ (count_fits (dense c) A) (by
    have size:=List.Nodup.length_le_card (nodup c)
    simpa using size)

end Paper7.CircuitLanguages.Relativized.CompactPad
#print axioms Paper7.CircuitLanguages.Relativized.CompactPad.full_field


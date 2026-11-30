import Paper7.NativeBooleanOriginalInputs

namespace Paper7.NativeBoolean

theorem ports_map (n : ℕ) (x : Fin n→Bool) : (inputPorts n).map x=(List.ofFn x).reverse:=by
  apply List.ext_getElem
  · simp only [List.length_map,input_ports_length,List.length_reverse,List.length_ofFn]
  · intro i hi hj
    simp only [inputPorts,List.getElem_map,List.getElem_ofFn,List.getElem_reverse,List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

def fromBits {R : Type} [Ring R] (xs : List Bool) (j : ℕ) : R:=
  match xs.reverse[j/18]? with | none=>0 | some b=>bit b

theorem initial_from_bits {R : Type} [Ring R] (n : ℕ) (x : Fin n→Bool) (j : ℕ) :
    initial (R:=R) (inputPorts n) x j=fromBits (List.ofFn x) j:=by
  unfold fromBits
  rw [←ports_map,List.getElem?_map]
  unfold initial
  cases (inputPorts n)[j/18]? <;> rfl

theorem initial_same_file {R : Type} [Ring R] (x : Fin n→Bool) (y : Fin m→Bool)
    (same : List.ofFn x=List.ofFn y) : initial (R:=R) (inputPorts n) x=initial (inputPorts m) y:=by
  funext j
  rw [initial_from_bits,initial_from_bits,same]

#print axioms initial_same_file
end Paper7.NativeBoolean

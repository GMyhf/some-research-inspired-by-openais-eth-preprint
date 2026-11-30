import Paper7.FinitePrecisionQuadratic
import Paper7.SharedCircuit

/-! Materialize the digits of each input once and use the same exposed list
in every Boolean verifier gate. -/

namespace Paper7.FinitePrecision.ParityCircuit

open Paper7.SharedCircuit

theorem unpack_length (w j:ℕ) (x:Word (width w j)) : (unpack w j x).length=j+1 := by
  rw [←ZMod.natCast_zmod_val x,unpack_correct,List.length_map,List.length_range]

noncomputable def literalBlock (m w j:ℕ) (x:Fin m→Word (width w j)) :
    Vector (Vector (Word w) (j+1)) m :=
  Vector.ofFn (fun i=>⟨(unpack w j (x i)).toArray,by simp [unpack_length]⟩)

theorem literalBlock_correct (m w j:ℕ) (n:Fin m→ℕ) (i:Fin m) (b:Fin (j+1)) :
    ((literalBlock m w j (fun u=>(n u:Word (width w j)))).get i).get b=
      (((n i).testBit b).toNat:Word w) := by
  simp [literalBlock,unpack_correct,Vector.get]

noncomputable def verified {m j C:ℕ} (g:Program (BoolGate (Fin m×Fin (j+1))) C)
    (x:Fin m→Word (width 1 j)) (o:Fin C) : Word 1 :=
  let B:=literalBlock m 1 j x
  let h:=compile (R:=Word 1) g
  h.body.values (fun p=>(B.get p.1).get p.2) (h.port o)

theorem verified_correct {m j C:ℕ} (g:Program (BoolGate (Fin m×Fin (j+1))) C)
    (n:Fin m→ℕ) (o:Fin C) :
    verified g (fun u=>(n u:Word (width 1 j))) o=
      SharedCircuit.bit (g.run (BoolGate.interpret (fun p=>(n p.1).testBit p.2)) o) := by
  rw [verified]
  have eq (p:Fin m×Fin (j+1)) :
      ((literalBlock m 1 j (fun u=>(n u:Word (width 1 j)))).get p.1).get p.2=
        SharedCircuit.bit ((n p.1).testBit p.2) := by
    rw [literalBlock_correct]
    cases (n p.1).testBit p.2 <;> simp [SharedCircuit.bit]
  simp only [eq]
  exact compiled_values g _ o

theorem verified_cost {m j C:ℕ} (g:Program (BoolGate (Fin m×Fin (j+1))) C) :
    m*instructions 1 j+(compile (R:=Word 1) g).length≤
      m*((j+1)*(4*Nat.clog 2 (j+1)+2))+2*C := by
  apply Nat.add_le_add _ (compiled_gate_count g)
  exact Nat.mul_le_mul_left _ (by simpa only [Nat.add_comm 1 j] using instructions_bound 1 j)

/-- Each operation in a quadratic stage is included: cubic, subtraction,
one total Newton gate, the complete shared geometric DAG, negation and multiplication. -/
def quadraticInstructions (w:ℕ) : ℕ→ℕ
  | 0=>(iter (Nat.clog 2 w)).gates
  | j+1=>(iter (Nat.clog 2 (1+width w j))).gates+4+
      (geo (width w j)).length+quadraticInstructions w j

theorem quadraticInstructions_bound (w j:ℕ) :
    quadraticInstructions w j≤(j+1)*(4*Nat.clog 2 (w+j)+7+5*(w+j).size) := by
  induction j with
  | zero=>simp [quadraticInstructions,iter_cost];omega
  | succ j ih=>
    rw [quadraticInstructions,iter_cost,width_eq,show 1+(w+j)=w+(j+1) by omega]
    have h:=Nat.clog_mono_right 2 (show w+j≤w+(j+1) by omega)
    have hs:=Nat.size_le_size (show w+j≤w+(j+1) by omega)
    have h' : 4*Nat.clog 2 (w+j)+7+5*(w+j).size ≤4*Nat.clog 2 (w+(j+1))+7+5*(w+(j+1)).size := by omega
    have h'' := ih.trans (Nat.mul_le_mul_left (j+1) h')
    have hg:=geo_cost (w+j)
    let B:=4*Nat.clog 2 (w+(j+1))+7+5*(w+(j+1)).size
    calc
      _≤B+(j+1)*B := by dsimp only [B];omega
      _=_ := by dsimp only [B];ring

#print axioms literalBlock_correct
#print axioms verified_correct
#print axioms verified_cost
#print axioms quadraticInstructions_bound

end Paper7.FinitePrecision.ParityCircuit

import Paper7.PrecisionTransportSignedCircuit

noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles.Signed
open NativeBoolean
def Gate.Within (n:ℕ):Gate→Prop
  | .literal ..=>True
  | .binary _ a b=>a<n ∧ b<n
def Legal (base:ℕ) (gs:List Gate):Prop:=∀i:Fin gs.length,(gs.get i).Within (base+i.val)
theorem earlier (B s base i:ℕ) (hi:i<base+s):addr (stride B) s i<base+stride B*s:=by
  by_cases h:i<s
  · have lhs:=Nat.mul_lt_mul_of_pos_left h (show 0<stride B by unfold stride;omega)
    rw [addr,Nat.min_eq_right h.le,Nat.sub_eq_zero_of_le h.le,Nat.add_zero];omega
  · rw [addr,Nat.min_eq_left (Nat.le_of_not_lt h)];omega
theorem zero_valid (d base:ℕ):Valid base (List.replicate d (Op.constant false)):=by
  intro i;change ((List.replicate d (Op.constant false))[i.val]'i.isLt).Within (base+i.val)
  rw [List.getElem_replicate];trivial
theorem legal_block (B s base:ℕ) (g:Gate) (valid:g.Within (base+s)):Valid (base+stride B*s) (block B s g):=by
  cases g with
  | literal neg bits=>exact valid_append _ _ _ (zero_valid _ _) (Literals.legal _ _ _)
  | binary k a b=>
    let d:=stride B-1;apply valid_append _ _ _ (zero_valid _ _)
    intro i;change Fin 1 at i;fin_cases i
    have av:=earlier B s base a valid.1;have bv:=earlier B s base b valid.2
    cases k <;> simp only [Kind.make,List.get_eq_getElem,List.getElem_cons_zero,Op.Within,
      List.length_replicate,Nat.add_zero] <;>omega
theorem compile_length (B s:ℕ) (gs:List Gate) (fits:∀g∈gs,Fits B g):
    (compile B s gs).length=stride B*gs.length:=by
  induction gs generalizing s with
  | nil=>simp [compile]
  | cons g gs ih=>
    rw [compile,List.length_append,block_length B s g (fits _ List.mem_cons_self),
      ih (s+1) (fun v hv=>fits _ (List.mem_cons_of_mem _ hv)),List.length_cons,Nat.mul_succ,Nat.add_comm]
theorem valid_from (B s base:ℕ) (gs:List Gate) (fits:∀g∈gs,Fits B g) (ear:Legal (base+s) gs):
    Valid (base+stride B*s) (compile B s gs):=by
  induction gs generalizing s with
  | nil=>intro i;exact Fin.elim0 i
  | cons g gs ih=>
    have first_:g.Within (base+s):=ear ⟨0,by simp⟩
    have rest:Legal (base+(s+1)) gs:=by
      intro i;have q:=ear ⟨i.val+1,by simp only [List.length_cons];omega⟩
      change (gs.get i).Within ((base+s)+(i.val+1)) at q
      simpa only [Nat.add_assoc,Nat.add_comm 1 i.val] using q
    apply valid_append _ _ _ (legal_block B s base g first_)
    rw [block_length B s g (fits _ List.mem_cons_self),Nat.add_assoc,←Nat.mul_succ]
    exact ih _ (fun v hv=>fits _ (List.mem_cons_of_mem _ hv)) rest
theorem valid (B base:ℕ) (gs:List Gate) (fits:∀g∈gs,Fits B g) (ear:Legal base gs):
    Valid base (compile B 0 gs):=by simpa only [Nat.mul_zero,Nat.add_zero] using valid_from B 0 base gs fits ear
end Paper7.NativeValueOracle.IntegerFiles.Signed
#print axioms Paper7.NativeValueOracle.IntegerFiles.Signed.valid

import Paper7.NativeFamilyStart
import Paper7.WordMultiTapeTableauBinary

/-! Fixed formula templates for the real family boot state. The public
dimensions occur only as unary intervals; the data file is read from
the same original raw input literals. -/
namespace Paper7.WordSimulation.MultiTape.FamilyTableau
open CounterCode.Stmt.Emitter BooleanTree UniformTableau NativeBinary

def lane (F : Family k) (v : Fin k→Term d) (n T pos : Term d) :
    Lane (k+F.recordPrinter.scratch+5) 8→Formula d
  | .inl _=>.branch pos T (.fixed true) (.fixed false)
  | .inr (i,j)=>if h:i.val<k then
      if j=Fin.last 7 then interval T (v ⟨i.val,h⟩) pos (.fixed true) else .fixed false
    else if i.val=k+F.recordPrinter.scratch+3 ∧ j=0 then
      interval T n pos (.bit (pos.minus T)) else .fixed false

theorem unary_interval (len T pos : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (interval T len pos (.fixed true)).value v m=
      UnaryLoader.bit (len.eval v) (-(T.eval v:ℤ)+(pos.eval v:ℤ)) := by
  rw [interval_value]
  change (if T.eval v≤pos.eval v ∧ pos.eval v<T.eval v+len.eval v then true else false)=_
  unfold UnaryLoader.bit
  by_cases h:T.eval v≤pos.eval v ∧ pos.eval v<T.eval v+len.eval v
  · rw [if_pos h,decide_eq_true (by omega)]
  · rw [if_neg h,decide_eq_false (by omega)]

theorem data_interval (n T pos : Term d) (v : Fin d→ℕ) (bits : Fin (n.eval v)→Bool)
    (m : ℤ→Bool) (raw : ∀i,m (i.val:ℕ)=bits i) :
    (interval T n pos (.bit (pos.minus T))).value v m=
      memory (List.ofFn bits) (-(T.eval v:ℤ)+(pos.eval v:ℤ)) := by
  rw [interval_value]
  let z:ℤ:= -(T.eval v:ℤ)+(pos.eval v:ℤ)
  by_cases inside:T.eval v≤pos.eval v ∧ pos.eval v<T.eval v+n.eval v
  · rw [if_pos inside,bit_value]
    have index : pos.eval v-T.eval v<n.eval v:=by omega
    let i : Fin (n.eval v):=⟨pos.eval v-T.eval v,index⟩
    have posz : z=(i.val:ℕ):=by dsimp [z,i];omega
    change m (i.val:ℕ)=memory (List.ofFn bits) z
    rw [raw,posz]
    simpa only [List.get_eq_getElem,List.getElem_ofFn] using
      (memory_at (List.ofFn bits) ⟨i.val,by simp only [List.length_ofFn];exact i.isLt⟩).symm
  · rw [if_neg inside]
    exact (memory_blank (List.ofFn bits) z (by simp only [List.length_ofFn];dsimp [z];omega)).symm

theorem lane_value (F : Family k) (params : Fin k→Term d) (n T pos : Term d) (v : Fin d→ℕ)
    (W : ℕ) (i : Fin W) (at_ : pos.eval v=i.val)
    (l : Lane (k+F.recordPrinter.scratch+5) 8) (bits : Fin (n.eval v)→Bool)
    (m : ℤ→Bool) (raw : ∀j,m (j.val:ℕ)=bits j) :
    (lane F params n T pos l).value v m=
      pin (-(T.eval v:ℤ)) (F.boot (fun j=>(params j).eval v) (memory (List.ofFn bits))) (.inr (l,i)):=by
  rcases l with j|⟨j,h⟩
  · rw [lane,branch_value,at_]
    simp only [pin,F.boot_heads]
    change (if i.val=T.eval v then true else false)=decide (0= -(T.eval v:ℤ)+(i.val:ℤ))
    split_ifs <;> simp_all;omega
  · simp only [lane,pin,F.boot_tape,position]
    split
    next parameter=>
      split
      · simpa only [at_] using unary_interval (params ⟨j.val,parameter⟩) T pos v m
      · rfl
    next other=>
      split
      · simpa only [at_] using data_interval n T pos v bits m raw
      · rfl

theorem lane_safe (F : Family k) (params : Fin k→Term d) (n T pos : Term d) (v : Fin d→ℕ)
    (l : Lane (k+F.recordPrinter.scratch+5) 8) : (lane F params n T pos l).safe v (n.eval v):=by
  rcases l with j|⟨j,h⟩
  · exact branch_safe _ _ _ _ _ _ trivial trivial
  · simp only [lane]
    split
    · split
      · apply branch_safe
        · exact branch_safe _ _ _ _ _ _ trivial trivial
        · trivial
      · trivial
    · split
      · simp only [interval,Formula.safe,Formula.tree,Term.minus,Term.plus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le]
        split <;> (try split) <;> first | trivial | (change pos.eval v-T.eval v<n.eval v;omega)
      · trivial

#print axioms lane_value
#print axioms lane_safe
end Paper7.WordSimulation.MultiTape.FamilyTableau

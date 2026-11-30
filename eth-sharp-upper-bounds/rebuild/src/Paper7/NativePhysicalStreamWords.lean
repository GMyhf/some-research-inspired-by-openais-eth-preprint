import Paper7.NativePhysicalStream
import Paper7.AlgebraPermissionExposedPairStream

/-! Filtering an evaluated public file script recovers its intended
concatenations and its nested loops in their actual chronological order. -/
noncomputable section
namespace Paper7.NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter PermissionBareRecordRelation PermissionExposedPairStream
open scoped Classical
attribute [local instance] Classical.propDecidable

def pairAt (p:Plan k) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ) (j:ℕ):Pair_:=
  (decide (output false U m C p v j),decide (output true U m C p v j))
def pairs (p:Plan k) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ):List Pair_:=
  (List.range (cells U p)).map (pairAt p U m C v)
def text_ (U:ℕ) (m:ℤ→Bool) (C:ℕ):{k:ℕ}→Plan k→(Fin k→ℕ)→List Bool
  | _,.bit en val,v=>if en.holds v m C then [decide (val.holds v m C)] else []
  | _,.seq p q,v=>text_ U m C p v++text_ U m C q v
  | _,.guard_ c p,v=>if c.holds v m C then text_ U m C p v else []
  | _,.loop p,v=>(List.range U).flatMap (fun j=>text_ U m C p (extend v j))

theorem range_blocks (n w:ℕ):List.range (n*w)=(List.range n).flatMap (fun t=>(List.range w).map (t*w+·)):=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Nat.succ_mul,List.range_add,List.range_succ,List.flatMap_append,List.flatMap_singleton,ih]

def one (z:Pair_):List Bool:=if z.1 then [z.2] else []
theorem chosen (p:Plan k) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ) (pos:0<U):selected (pairs p U m C v)=text_ U m C p v:=by
  let select_ {d:ℕ} (P:Plan d) (w:Fin d→ℕ) (j:ℕ):=one (pairAt P U m C w j)
  have full {d:ℕ} (P:Plan d) (w:Fin d→ℕ):selected (pairs P U m C w)=(List.range (cells U P)).flatMap (select_ P w):=by
    rw [selected,pairs,List.flatMap_map];rfl
  induction p with
  | bit e f=>
    rw [full];change one (pairAt (.bit e f) U m C v 0)++[]=_
    simp [one,pairAt,output,text_]
  | seq p q lp rp=>
    rw [full];change (List.range (cells U p+cells U q)).flatMap _=_
    rw [List.range_add,List.flatMap_append,List.flatMap_map,text_,←lp v,←rp v,full,full];congr 1
    · apply List.flatMap_congr;intro j hj;have in_:=List.mem_range.mp hj
      simp only [select_,one,pairAt,output,if_pos in_]
    · apply List.flatMap_congr;intro j _
      simp only [select_,one,pairAt,output,if_neg (by omega:¬cells U p+j<cells U p),Nat.add_sub_cancel_left]
  | guard_ c p ih=>
    rw [full,text_];by_cases yes:c.holds v m C
    · rw [if_pos yes,←ih v,full];apply List.flatMap_congr;intro j _;simp only [select_,one,pairAt,output,yes,true_and]
    · rw [if_neg yes];apply List.flatMap_eq_nil_iff.mpr;intro j _;simp only [select_,one,pairAt,output,yes,false_and,decide_false,Bool.false_eq_true,if_false]
  | loop p ih=>
    rw [full,text_];change (List.range (U*cells U p)).flatMap _=_
    rw [range_blocks,List.flatMap_assoc];apply List.flatMap_congr;intro t ht
    rw [←ih (extend v t),full,List.flatMap_map];apply List.flatMap_congr;intro j hj
    have hi:=List.mem_range.mp hj;have lt:=List.mem_range.mp ht;have pw:=positive p pos
    have div:(t*cells U p+j)/cells U p=t:=by rw [Nat.mul_comm t _,Nat.mul_add_div pw,Nat.div_eq_of_lt hi,Nat.add_zero]
    have mod_:(t*cells U p+j)%cells U p=j:=by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi]
    simp only [select_,one,pairAt,output,div,mod_,lt,true_and]

end Paper7.NativePhysicalSlots.Stream
#print axioms Paper7.NativePhysicalSlots.Stream.chosen

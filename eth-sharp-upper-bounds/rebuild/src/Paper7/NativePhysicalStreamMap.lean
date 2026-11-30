import Paper7.NativePhysicalStreamBytes

/-! A public Boolean file can be expanded into a fixed symbol
alphabet, or replaced by one of two original field windows selected
by an actual tested bit. -/
noncomputable section
namespace Paper7.NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open scoped Classical
attribute [local instance] Classical.propDecidable

def switch (c:Rel k) (yes no:Plan k):Plan k:=.seq (.guard_ c yes) (.guard_ (.not c) no)
def literal (xs:List Bool):Plan k:=append (xs.map (fun b=>put (fixed b)))
def many (count:Term k) (b:Bool):Plan k:=times count (put (fixed b))
def expand (code:Bool→List Bool):{k:ℕ}→Plan k→Plan k
  | _,.bit active data=>.guard_ active (switch data (literal (code true)) (literal (code false)))
  | _,.guard_ c body=>.guard_ c (expand code body)
  | _,.seq l r=>.seq (expand code l) (expand code r)
  | _,.loop p=>.loop (expand code p)

theorem switch_ (c:Rel k) (p q:Plan k) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ):
    text_ U m C (switch c p q) v=if c.holds v m C then text_ U m C p v else text_ U m C q v:=by
  by_cases yes:c.holds v m C <;>simp [switch,text_,Rel.holds,yes]

theorem literal_ (xs:List Bool) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ):text_ U m C (literal xs) v=xs:=by
  rw [literal,append_,List.flatMap_map]
  have at_ (x:Bool):text_ U m C (put (fixed x)) v=[x]:=by rw [one_];exact congrArg (fun b=>[b]) (determined x _ (fixed_ ..))
  simp only [at_,List.flatMap_singleton']
theorem many_ (n:Term k) (b:Bool) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ) (limit:n.eval v≤U):
    text_ U m C (many n b) v=List.replicate (n.eval v) b:=by
  have at_ (i:ℕ):text_ U m C (put (fixed b)) (extend v i)=[b]:=by rw [one_];exact congrArg (fun x=>[x]) (determined b _ (fixed_ ..))
  rw [many,repeat_ _ _ _ _ _ _ limit];simp only [at_,←List.map_eq_flatMap,List.map_const',List.length_range]
theorem expanded (code:Bool→List Bool) (p:Plan k) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ):
    text_ U m C (expand code p) v=(text_ U m C p v).flatMap code:=by
  induction p with
  | bit en b=>
    change (if en.holds v m C then _ else [])=_
    rw [switch_,literal_,literal_,text_];by_cases e:en.holds v m C
    · rw [if_pos e,if_pos e,List.flatMap_singleton];by_cases h:b.holds v m C <;>simp [h]
    · rw [if_neg e,if_neg e,List.flatMap_nil]
  | seq l r hl hr=>simp only [expand,text_,List.flatMap_append,hl,hr]
  | guard_ b p h=>simp only [expand,text_];split <;>simp [h]
  | loop p h=>simp only [expand,text_,List.flatMap_assoc,h]

end Paper7.NativePhysicalSlots.Stream
#print axioms Paper7.NativePhysicalSlots.Stream.expanded

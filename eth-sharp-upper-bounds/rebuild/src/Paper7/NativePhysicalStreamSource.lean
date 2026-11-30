import Paper7.NativePhysicalStreamWords

/-! Concatenation, public bounded loops, singleton selections, and
one actual RAM bit are enough to describe the source serializer. -/
noncomputable section
namespace Paper7.NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField
open scoped Classical
attribute [local instance] Classical.propDecidable

def yes:{k:ℕ}→Rel k:=fun {_}=>.pure_ (.eq (.constant 0) (.constant 0))
def no:{k:ℕ}→Rel k:=fun {_}=>.not yes
def fixed (b:Bool):Rel k:=if b then yes else no
def put (bit:Rel k):Plan k:=.bit yes bit
def skip_:Plan k:=.guard_ no (put no)
def append (xs:List (Plan k)):Plan k:=xs.foldr Plan.seq skip_
def times (n:Term k) (body:Plan (k+1)):Plan k:=.loop (.guard_ (.pure_ (less index n.up)) body)
def select_ (c:Rel (k+1)) (body:Plan (k+1)):Plan k:=.loop (.guard_ c body)

theorem yes_ (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ):yes.holds v m C:=rfl
theorem fixed_ (b:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ):(fixed b).holds v m C↔b=true:=by cases b <;>simp [fixed,no,yes,Rel.holds,Test.holds]
theorem one_ (f:Rel k) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ):text_ U m C (put f) v=[decide (f.holds v m C)]:=if_pos (yes_ ..)
theorem skipped (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ):text_ U m C skip_ v=[]:=if_neg (fun h=>h (yes_ ..))
theorem append_ (ps:List (Plan k)) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ):
    text_ U m C (append ps) v=ps.flatMap (fun p=>text_ U m C p v):=by
  induction ps with
  | nil=>exact skipped ..
  | cons p ps ih=>change text_ U m C p v++text_ U m C (append ps) v=_;rw [ih];rfl

theorem repeat_ (n:Term k) (p:Plan (k+1)) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ) (limit:n.eval v≤U):
    text_ U m C (times n p) v=(List.range (n.eval v)).flatMap (fun i=>text_ U m C p (extend v i)):=by
  let N:=n.eval v
  let f:=fun i=>if i<N then text_ U m C p (extend v i) else []
  have form:text_ U m C (times n p) v=(List.range U).flatMap f:=by
    apply List.flatMap_congr;intro i _
    change (if (less index n.up).holds (extend v i) then _ else _)=_
    rw [less_,index_value,Term.lifted];by_cases hi:i<N <;>simp [f,N] at hi ⊢
  have split:List.range U=List.range N++(List.range (U-N)).map (N+·):=by
    calc List.range U=List.range (N+(U-N)):=congrArg List.range (by omega)
         _=_:=List.range_add
  rw [form,split,List.flatMap_append,List.flatMap_map]
  have empty:((List.range (U-N)).flatMap (fun j=>f (N+j)))=[]:=by
    apply List.flatMap_eq_nil_iff.mpr;intro i _;exact if_neg (by omega)
  change _++((List.range (U-N)).flatMap (fun j=>f (N+j)))=_
  rw [empty,List.append_nil];apply List.flatMap_congr;intro i hi;exact if_pos (List.mem_range.mp hi)

theorem selected_ (c:Rel (k+1)) (p:Plan (k+1)) (U:ℕ) (m:ℤ→Bool) (C x:ℕ) (v:Fin k→ℕ)
    (small:x<U) (only_:∀j<U,c.holds (extend v j) m C↔j=x):
    text_ U m C (select_ c p) v=text_ U m C p (extend v x):=by
  let f:=fun j=>if c.holds (extend v j) m C then text_ U m C p (extend v j) else []
  have split:List.range U=List.range x++x::(List.range (U-(x+1))).map (x+1+·):=by
    calc List.range U=List.range ((x+1)+(U-(x+1))):=congrArg List.range (by omega)
         _=_:=by rw [List.range_add,List.range_succ,List.append_assoc];rfl
  have l:(List.range x).flatMap f=[]:=by
    apply List.flatMap_eq_nil_iff.mpr;intro j hi;have lt:=List.mem_range.mp hi
    exact if_neg (fun yes=>lt.ne ((only_ j (lt.trans small)).mp yes))
  have r:((List.range (U-(x+1))).map (x+1+·)).flatMap f=[]:=by
    apply List.flatMap_eq_nil_iff.mpr;intro j hj;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hj;have ib:=List.mem_range.mp hi
    exact if_neg (fun h=>by have:= (only_ _ (by omega)).mp h;omega)
  change (List.range U).flatMap f=_
  rw [split,List.flatMap_append,List.flatMap_cons,l,r,List.nil_append,List.append_nil];exact if_pos ((only_ _ small).mpr rfl)

end Paper7.NativePhysicalSlots.Stream
#print axioms Paper7.NativePhysicalSlots.Stream.selected_

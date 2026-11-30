import Paper7.CircuitLanguageUnaryBoundaries

namespace Paper7.NativeCounterUnaryRead
open CircuitLanguages CircuitLanguages.Preparation Relativized Counter ReductionLanguages WordSimulation.MultiTape
open UnaryFields (Part split rest used row)

def code (i:Fin r):Code r 2:=⟨0,1,fun pc sn=>
  if pc≠0 then .stop else if sn.present then
    .move ⟨if sn.value then 0 else 1,.right,fun j=>if sn.value && decide (j=i) then .right else .stay,none⟩
  else .stop⟩
def labels (i:Fin r) (v:Fin r→ℕ) (n:ℕ):Fin r→ℕ:=fun j=>if j=i then v i+n else v j
def record (pos:ℕ) (v:Fin r→ℕ) (os:Word):Data r:=⟨pos,v,os⟩

theorem labels_zero (i:Fin r) (v:Fin r→ℕ):labels i v 0=v:=by
  funext j
  by_cases eq_:j=i <;> simp [labels,eq_]

theorem one (i:Fin r) (l tail os:Word) (v:Fin r→ℕ) (k:ℕ) (A:Word→Bool) (b:Bool):
    tick (code i) (Fields.word (l++b::tail)) A ((record l.length (labels i v k) os).atPC 0)=
      (record (l.length+1) (labels i v (k+b.toNat)) os).atPC (if b then 0 else 1):=by
  have cell:=Tagged.at_first l tail b
  simp only [tick,code,record,Data.atPC,snapshot,ne_eq,not_true_eq_false,if_false,cell,if_true]
  cases b <;> simp [edit,Move.int,Move.code,displacement,emit]
  all_goals funext j;by_cases eq_:j=i <;> simp [labels,eq_,Move.nat,Nat.add_assoc]

theorem prefix_run (i:Fin r) (l tail os:Word) (v:Fin r→ℕ) (k n:ℕ) (A:Word→Bool):
    steps (code i) (Fields.word (l++(List.replicate n true++tail))) A
      ((record l.length (labels i v k) os).atPC 0) n=
      (record (l.length+n) (labels i v (k+n)) os).atPC 0:=by
  induction n generalizing l k with
  | zero=>simp [steps]
  | succ n ih=>
    let t:=List.replicate n true++tail
    change steps _ (Fields.word (l++true::t)) A _ (n+1)=_
    rw [Nat.add_comm n 1,add_steps]
    simp only [steps]
    rw [one i l t os v k A true]
    have more:=ih (l++[true]) (k+1)
    simpa only [t,List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,
      Bool.toNat_true,if_true,Nat.add_assoc,Nat.add_comm 1 n] using more

theorem parsed (i:Fin r) (l tail os:Word) (v:Fin r→ℕ) (n:ℕ) (A:Word→Bool):
    Ends (code i) (Fields.word (l++(Fields.unary n++tail))) A (record l.length v os)
      (record (l.length+n+1) (labels i v n) os) 1 (n+1):=by
  let seen:=l++List.replicate n true
  let x:=Fields.word (l++(Fields.unary n++tail))
  have pre:=prefix_run i l (false::tail) os v 0 n A
  have mid:steps (code i) x A ((record l.length v os).atPC 0) n=
      (record seen.length (labels i v n) os).atPC 0:=by
    simpa [x,seen,Fields.unary,List.append_assoc,labels_zero] using pre
  have last:=one i seen tail os v n A false
  refine ⟨n+1,le_rfl,?_,rfl⟩
  change tick (code i) x A (steps (code i) x A ((record l.length v os).atPC 0) n)=_
  rw [mid]
  simpa [x,seen,Fields.unary,List.append_assoc] using last

theorem total (i:Fin r) (l w os:Word) (v:Fin r→ℕ) (A:Word→Bool):
    let p:=split w
    Runs (.ofCode (code i)) (Fields.word (l++w)) A (record l.length v os)
      (record (l.length+used p) (labels i v p.n) os) (p.n+1):=by
  let p:=split w
  change Runs _ _ A _ (record (l.length+used p) (labels i v p.n) os) (p.n+1)
  have form:row p=w:=UnaryFields.original w
  cases h:p.tail with
  | some t=>
    have eq_:w=Fields.unary p.n++t:=by simpa [row,h,Fields.unary,List.append_assoc] using form.symm
    have run_:=parsed i l t os v p.n A
    exact ⟨(1:Fin 2),by simpa only [eq_,used,h,Option.isSome_some,Bool.toNat_true,Nat.add_assoc] using run_⟩
  | none=>
    have eq_:w=List.replicate p.n true:=by simpa [row,h] using form.symm
    have pre:=prefix_run i l [] os v 0 p.n A
    refine ⟨(0:Fin 2),p.n,Nat.le_succ _,?_,?_⟩
    · simpa only [eq_,List.append_nil,labels_zero,Nat.zero_add,used,h,Option.isSome_none,
        Bool.toNat_false,Nat.add_zero] using pre
    · have end_:l.length+p.n=(Fields.word (l++w)).1:=by rw [eq_];simp only [Fields.word,List.length_append,List.length_replicate]
      change (code i).fetch 0 (snapshot _ ((record (l.length+used p) (labels i v p.n) os).atPC (0:Fin 2)))=.stop
      simp [code,record,Data.atPC,snapshot,used,h,end_,Counter.after_cell]

def front (p:Part):Word:=List.replicate p.n true++if p.tail.isSome then [false] else []
theorem front_length (p:Part):(front p).length=used p:=by cases h:p.tail <;> simp [front,used,h]
theorem front_rest (w:Word):front (split w)++rest (split w)=w:=by
  have h:=UnaryFields.original w
  cases p:(split w).tail <;> simpa [front,rest,row,p,List.append_assoc] using h

theorem split_unary (n:ℕ) (xs:Word):split (Fields.unary n++xs)=⟨n,some xs⟩:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change split (true::(Fields.unary n++xs))=_
    rw [split,ih]

end Paper7.NativeCounterUnaryRead
#print axioms Paper7.NativeCounterUnaryRead.total

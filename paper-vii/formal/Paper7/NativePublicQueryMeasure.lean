import Paper7.NativePublicQueryAlphabet
import Paper7.WordMultiTapeEmitterPhysical
import Paper7.WordMultiTapeCounterFoldCost

/-! All public dimensions and the literal prefix length are discovered
by a real first pass. The one boundary token is not a dimension unit. -/
namespace Paper7.NativeBoolean.ParameterStream
open WordSimulation.MultiTape CounterCode Stmt Emitter
open RawFamily (Token)

def key:Token (k+1)→Option (Fin (k+1))
  | .parameter i=>if i.val<k then some i else none
  | .payload _=>some (Fin.last k)
  | .end_=>none

def sourceFile (v:Fin k→ℕ) (pre:List Bool):List (Token (k+1)):=
  RawFamily.header (extend v 0) k (by omega)++[.parameter (Fin.last k)]++pre.map .payload++[.end_]
def dimensions (v:Fin k→ℕ) (pre:List Bool):Fin (k+1)→ℕ:=extend v pre.length

def measure (d:ℕ) (s:Token (k+1)):Stmt Symbol (k+1+d):=
  match key s with | none=>.skip | some i=>.inc (source (k+1) d i)
def tally (v:Fin (k+1)→ℕ) (s:Token (k+1)):Fin (k+1)→ℕ:=
  match key s with | none=>v | some i=>Function.update v i (v i+1)
def counted (v:Fin (k+1)→ℕ):List (Token (k+1))→(Fin (k+1)→ℕ)
  | []=>v | s::ss=>counted (tally v s) ss
def store (d:ℕ) (v:Fin (k+1)→ℕ) (xs:List Symbol):Store Symbol (k+1+d):=⟨rawValues d v,xs⟩

theorem raw_update (d:ℕ) (v:Fin h→ℕ) (i:Fin h):
    Function.update (rawValues d v) (source h d i) (rawValues d v (source h d i)+1)=
      rawValues d (Function.update v i (v i+1)):=by
  funext j
  by_cases eq:j=source h d i
  · subst j;simp [rawValues,source,i.isLt]
  · rw [Function.update_of_ne eq]
    unfold rawValues
    split
    next h=>
      have ne:(⟨j.val,h⟩:Fin _)≠i:=by
        intro e;apply eq;apply Fin.ext
        change j.val=i.val
        exact congrArg (fun x:Fin _=>x.val) e
      rw [Function.update_of_ne ne]
    next h=>rfl

theorem measured_one (d:ℕ) (v:Fin (k+1)→ℕ) (out:List Symbol) (s:Token (k+1)):
    Does (measure d s) (store d v out) 1 (store d (tally v s) out):=by
  unfold measure tally
  cases e:key s with
  | none=>exact Does.skip _
  | some i=>
    have h:=Does.inc (store d v out) (source (k+1) d i)
    have upd (r:Fin (k+1+d)→ℕ) (j:Fin (k+1+d)) (x:ℕ):CounterCode.update r j x=Function.update r j x:=by
      funext l;simp only [CounterCode.update,Function.update_apply]
    simpa only [store,upd,raw_update] using h

theorem measured_all (d:ℕ) (v:Fin (k+1)→ℕ) (out:List Symbol) (xs:List (Token (k+1))):
    Fold.Pass (measure d) (store d v out) xs (2*xs.length) (store d (counted v xs) out):=by
  induction xs generalizing v with
  | nil=>exact Fold.Pass.nil _
  | cons s ss ih=>
    simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm,counted] using
      Fold.Pass.cons (measured_one d v out s) (ih (tally v s))

theorem counted_coordinate (v:Fin (k+1)→ℕ) (xs:List (Token (k+1))) (i:Fin (k+1)):
    counted v xs i=v i+(xs.filter (fun s=>key s==some i)).length:=by
  induction xs generalizing v with
  | nil=>simp [counted]
  | cons s ss ih=>
    rw [counted,ih]
    cases e:key s with
    | none=>simp [tally,e]
    | some j=>
      by_cases eq:i=j
      · subst i;simp [tally,e,Nat.add_assoc,Nat.add_comm]
      · have ne:j≠i:=Ne.symm eq;simp [tally,e,eq,ne]

theorem header_count (v:Fin (k+1)→ℕ) (n:ℕ) (hn:n≤k) (i:Fin (k+1)):
    ((RawFamily.header v n (by omega)).filter (fun s=>key s==some i)).length=
      if i.val<n then v i else 0:=by
  induction n with
  | zero=>simp [RawFamily.header]
  | succ n ih=>
    let j:Fin (k+1):=⟨n,by omega⟩
    have kj:key (Token.parameter j)=some j:=if_pos (by dsimp [j];omega)
    change ((_++List.replicate (v j) (Token.parameter j)).filter _).length=_
    rw [List.filter_append,List.length_append,ih (by omega)]
    by_cases eq:i=j
    · subst i
      simp only [j,show ¬n<n by omega,if_false,kj,List.filter_replicate,beq_self_eq_true,
        if_true,List.length_replicate,Nat.zero_add,show n<n+1 by omega,if_true]
    · have ne:j≠i:=Ne.symm eq
      have nv:i.val≠n:=fun h=>eq (Fin.ext h)
      have step:(i.val<n+1)=(i.val<n):=propext (by omega)
      simp only [kj,List.filter_replicate,beq_iff_eq,Option.some.injEq,ne,if_false,List.length_nil,Nat.add_zero,step]

theorem counted_source (v:Fin k→ℕ) (pre:List Bool):
    counted (fun _=>0) (sourceFile v pre)=dimensions v pre:=by
  funext i
  rw [counted_coordinate]
  simp only [Nat.zero_add,sourceFile,List.filter_append,List.length_append]
  rw [header_count (extend v 0) k le_rfl]
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [key,dimensions,extend,List.filter_map,Function.comp_def]
  · have ne:(Fin.last k:Fin (k+1))≠j.castSucc:=by
      intro h;have hv:=congrArg Fin.val h
      change k=j.val at hv
      have:=j.isLt;omega
    simp [key,dimensions,extend,List.filter_map,Function.comp_def,j.isLt,ne]

theorem original_measure (d:ℕ) (v:Fin k→ℕ) (pre:List Bool):
    Fold.Pass (measure d) (Fold.Replay.zero Symbol (k+1+d)) (sourceFile v pre)
      (2*(sourceFile v pre).length) (store d (dimensions v pre) []):=by
  have h:=measured_all d (fun _=>0) [] (sourceFile v pre)
  rw [counted_source] at h
  convert h using 1
  apply Store.extensional
  · intro i;simp [Fold.Replay.zero,store,rawValues]
  · rfl

#print axioms original_measure
end Paper7.NativeBoolean.ParameterStream

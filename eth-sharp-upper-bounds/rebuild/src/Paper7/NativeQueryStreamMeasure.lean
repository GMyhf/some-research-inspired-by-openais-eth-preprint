import Paper7.NativeArithmeticTransposeAlphabet
import Paper7.WordMultiTapeEmitterPhysical
import Paper7.WordMultiTapeCounterFoldCost

/-! A first physical scan reads four unary public dimensions and the
actual public bit string. No parameter head is supplied already loaded. -/
namespace Paper7.NativeBoolean.QueryStream
open WordSimulation.MultiTape CounterCode Stmt Emitter

def key : Symbol→Option (Fin 5)
  | .tick=>some 0 | .divider=>some 1 | .finish .add=>some 2
  | .finish .sub=>some 3 | .literal _=>some 4 | _=>none

def sourceFile (v : Fin 4→ℕ) (pre : List Bool) : List Symbol:=
  List.replicate (v 0) .tick++List.replicate (v 1) .divider++
  List.replicate (v 2) (.finish .add)++List.replicate (v 3) (.finish .sub)++
  [.finish .mul]++pre.map .literal++[.blank]

def dimensions (v : Fin 4→ℕ) (pre : List Bool) : Fin 5→ℕ:=extend v pre.length

def measure (d : ℕ) (s : Symbol) : Stmt Symbol (5+d):=
  match key s with | none=>.skip | some i=>.inc (source 5 d i)

def tally (v : Fin 5→ℕ) (s : Symbol) : Fin 5→ℕ:=
  match key s with | none=>v | some i=>Function.update v i (v i+1)

def counted (v : Fin 5→ℕ) : List Symbol→(Fin 5→ℕ)
  | []=>v | s::ss=>counted (tally v s) ss

def store (d : ℕ) (v : Fin 5→ℕ) (xs : List Symbol) : Store Symbol (5+d):=⟨rawValues d v,xs⟩

theorem raw_update (d : ℕ) (v : Fin 5→ℕ) (i : Fin 5) :
    Function.update (rawValues d v) (source 5 d i) (rawValues d v (source 5 d i)+1)=
      rawValues d (Function.update v i (v i+1)):=by
  funext j
  by_cases eq:j=source 5 d i
  · subst j
    simp [rawValues,source,i.isLt]
  · rw [Function.update_of_ne eq]
    unfold rawValues
    split
    next h=>
      have ne : (⟨j.val,h⟩ : Fin 5)≠i:=by
        intro e
        apply eq
        apply Fin.ext
        change j.val=i.val
        exact congrArg (fun x : Fin 5=>x.val) e
      rw [Function.update_of_ne ne]
    next h=>rfl

theorem measured_one (d : ℕ) (v : Fin 5→ℕ) (out : List Symbol) (s : Symbol) :
    Does (measure d s) (store d v out) 1 (store d (tally v s) out):=by
  unfold measure tally
  cases e:key s with
  | none=>exact Does.skip _
  | some i=>
    have h:=Does.inc (store d v out) (source 5 d i)
    have upd (r : Fin (5+d)→ℕ) (j : Fin (5+d)) (x : ℕ) :
        CounterCode.update r j x=Function.update r j x:=by
      funext l
      simp only [CounterCode.update,Function.update_apply]
    simpa only [store,upd,raw_update] using h

theorem measured_all (d : ℕ) (v : Fin 5→ℕ) (out : List Symbol) (xs : List Symbol) :
    Fold.Pass (measure d) (store d v out) xs (2*xs.length) (store d (counted v xs) out):=by
  induction xs generalizing v with
  | nil=>exact Fold.Pass.nil _
  | cons s ss ih=>
    simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm,counted] using
      Fold.Pass.cons (measured_one d v out s) (ih (tally v s))

theorem counted_coordinate (v : Fin 5→ℕ) (xs : List Symbol) (i : Fin 5) :
    counted v xs i=v i+(xs.filter (fun s=>key s==some i)).length:=by
  induction xs generalizing v with
  | nil=>simp [counted]
  | cons s ss ih=>
    rw [counted,ih]
    cases e:key s with
    | none=>simp [tally,e]
    | some j=>
      by_cases eq:i=j
      · subst i
        simp [tally,e,Nat.add_assoc,Nat.add_comm]
      · have ne : j≠i:=Ne.symm eq
        simp [tally,e,eq,ne]

theorem counted_source (v : Fin 4→ℕ) (pre : List Bool) :
    counted (fun _=>0) (sourceFile v pre)=dimensions v pre:=by
  funext i
  rw [counted_coordinate]
  fin_cases i <;>
    simp [sourceFile,key,dimensions,extend,List.filter_map,Function.comp_def] <;> rfl

theorem original_measure (d : ℕ) (v : Fin 4→ℕ) (pre : List Bool) :
    Fold.Pass (measure d) (Fold.Replay.zero Symbol (5+d)) (sourceFile v pre)
      (2*(sourceFile v pre).length) (store d (dimensions v pre) []):=by
  have h:=measured_all d (fun _=>0) [] (sourceFile v pre)
  rw [counted_source] at h
  convert h using 1
  apply Store.extensional
  · intro i
    simp [Fold.Replay.zero,store,rawValues]
  · rfl

#print axioms original_measure
end Paper7.NativeBoolean.QueryStream

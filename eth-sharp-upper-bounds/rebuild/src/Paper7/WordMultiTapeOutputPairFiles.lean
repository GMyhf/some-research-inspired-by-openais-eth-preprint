import Paper7.WordMultiTapeOutputPairs
import Paper7.CircuitLanguageResidueSlices

/-! The actual emit-if source pairs preserve symbol order and every
bit within each symbol, including zero-valued data bits. -/
namespace Paper7.WordSimulation.MultiTape.OutputPairs
open CounterCode.Stmt.Emitter BooleanTree UniformTableau Interpreter Cuboid
open CircuitLanguages.Preparation FamilyFile

def selection {B : ℕ} (U T : Term d):Selection d where
  count:=T.times (.constant B)
  active:=U.up.plus ((Term.constant 2).times (ResidueSlices.index d))
  value:=(U.up.plus ((Term.constant 2).times (ResidueSlices.index d))).plus (.constant 1)

theorem pairs (U T : Term d) (v : Fin d→ℕ) :
    (selection (B:=B) U T).pairs v=(List.range (T.eval v*B)).map (fun i=>(U.eval v+2*i,U.eval v+2*i+1)):=by
  simp only [Selection.pairs,selection,Term.times_value,Term.plus,Term.eval,Bin.eval,Term.lifted,
    ResidueSlices.index,extend,Fin.lastCases_last]

theorem fields_append (m : ℤ→Bool) (xs ys : List (ℕ×ℕ)) :
    Guarded.fields m 0 (xs++ys)=Guarded.fields m 0 xs++Guarded.fields m 0 ys:=by
  induction xs with
  | nil=>rfl
  | cons p ps ih=>
    simp only [List.cons_append,Guarded.fields]
    split <;>simp only [ih,List.cons_append]

theorem row_fields (m : ℤ→Bool) (U B t : ℕ) (active : Bool) (bits : ℕ→Bool) (hs : List ℕ)
    (flag_ : ∀h∈hs,m (U+2*(t*B+h):ℕ)=active)
    (cells : ∀h∈hs,m (U+2*(t*B+h)+1:ℕ)=bits h) :
    Guarded.fields m 0 (hs.map (fun h=>(U+2*(t*B+h),U+2*(t*B+h)+1)))=
      if active then hs.map bits else []:=by
  induction hs with
  | nil=>cases active <;>rfl
  | cons h hs ih=>
    simp only [List.map_cons,Guarded.fields,zero_add,flag_ h List.mem_cons_self,cells h List.mem_cons_self]
    rw [ih (fun i hi=>flag_ i (List.mem_cons_of_mem _ hi)) (fun i hi=>cells i (List.mem_cons_of_mem _ hi))]
    cases active <;>rfl

theorem flat_fields (m : ℤ→Bool) (U B T : ℕ) (active : ℕ→Bool) (bits : ℕ→ℕ→Bool)
    (flags : ∀t<T,∀h<B,m (U+2*(t*B+h):ℕ)=active t)
    (cells : ∀t<T,∀h<B,m (U+2*(t*B+h)+1:ℕ)=bits t h) :
    Guarded.fields m 0 ((List.range (T*B)).map (fun i=>(U+2*i,U+2*i+1)))=
      (List.range T).flatMap (fun t=>if active t then (List.range B).map (bits t) else []):=by
  induction T with
  | zero=>simp only [Nat.zero_mul,List.range_zero,List.map_nil,Guarded.fields,List.flatMap_nil]
  | succ T ih=>
    rw [Nat.succ_mul,List.range_add,List.map_append,fields_append,List.map_map]
    rw [ih (fun t ht=>flags t (by omega)) (fun t ht=>cells t (by omega))]
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    congr 1
    exact row_fields m U B T (active T) (bits T) (List.range B)
      (fun h hh=>flags T (by omega) h (List.mem_range.mp hh))
      (fun h hh=>cells T (by omega) h (List.mem_range.mp hh))

theorem selected_file (U T : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (bits : ℕ→ℕ→Bool)
    (cells : ∀t<T.eval v,∀h<B,∀j<2,m (index (U.eval v) B 2 t h j)=result (B:=B) bits t h j) :
    Guarded.fields m 0 ((selection (B:=B) U T).pairs v)=
      (List.range (T.eval v)).flatMap (fun t=>if (List.finRange B).any (fun h=>bits t h.val)
        then (List.range B).map (bits t) else []):=by
  rw [pairs]
  apply flat_fields
  · intro t ht h hh
    have read_:=cells t ht h hh 0 (by omega)
    have addr:index (U.eval v) B 2 t h 0=U.eval v+2*(t*B+h):=by unfold index;ring
    rw [addr] at read_
    exact read_
  · intro t ht h hh
    have read_:=cells t ht h hh 1 (by omega)
    have addr:index (U.eval v) B 2 t h 1=U.eval v+2*(t*B+h)+1:=by unfold index;ring
    rw [addr] at read_
    exact read_

#print axioms selected_file
end Paper7.WordSimulation.MultiTape.OutputPairs

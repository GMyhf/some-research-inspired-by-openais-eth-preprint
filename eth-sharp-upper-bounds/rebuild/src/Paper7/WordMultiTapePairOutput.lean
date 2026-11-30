import Paper7.CircuitLanguageResidueInnerPair
import Paper7.CircuitLanguageFamilyFileEmission
import Paper7.CircuitLanguageFields

/-! Materialize and emit the complete standard self-delimiting pair of
two existing Boolean regions, retaining every zero data bit. -/
namespace Paper7.WordSimulation.MultiTape.PairOutput
open CounterCode.Stmt.Emitter Interpreter Flat BooleanTree UniformTableau
open CircuitLanguages.Preparation ReductionLanguages CircuitLanguages

def marker (U : Term d):Family d:=.gate (.constant 0) (.constant 0) U (Flat.mask (fun _ _=>true))
def program (n w a c U : Term d):Family d:=
  .seq (marker U) (ResidueSlices.paint (ResidueInner.length_ n w) (ResidueVerdict.next U)
    (ResidueInner.digit n.up a.up c.up (ResidueSlices.index d)))
def selection (n w U : Term d):FamilyFile.Selection d where
  count:=ResidueInner.length_ n w
  active:=U.up
  value:=(ResidueVerdict.next U).up.plus (ResidueSlices.index d)

theorem marked (U : Term d) (v : Fin d→ℕ) (m : ℤ→Bool):
    rows 0 m ((marker U).rows v)=Function.update m (U.eval v:ℤ) true:=by
  simp only [marker,Family.rows,rows,writeRow,Term.eval,zero_add,Nat.cast_zero,Flat.mask_value]

theorem pairs (n w U : Term d) (v : Fin d→ℕ):
    (selection n w U).pairs v=(List.range ((n.eval v+1)+(n.eval v+w.eval v))).map
      (fun i=>(U.eval v,U.eval v+1+i)):=by
  simp only [selection,FamilyFile.Selection.pairs,ResidueInner.length_,ResidueVerdict.next,
    Term.plus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last]

theorem enabled (m : ℤ→Bool) (flag b : ℕ) (is : List ℕ) (on_:m flag=true):
    Guarded.fields m 0 (is.map (fun i=>(flag,b+i)))=is.map (fun i=>m (b+i:ℕ)):=by
  induction is with
  | nil=>rfl
  | cons i is ih=>simp only [List.map_cons,Guarded.fields,zero_add,on_,if_true,ih]

theorem complete (m : ℤ→Bool) (flag b L : ℕ) (f : Fin L→Bool) (on_:m flag=true)
    (values : ∀i : Fin L,m (b+i.val:ℕ)=f i):
    Guarded.fields m 0 ((List.range L).map (fun i=>(flag,b+i)))=List.ofFn f:=by
  rw [enabled m flag b _ on_]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact values ⟨i,by simpa only [List.length_map,List.length_range] using hi⟩

theorem file (n w a c U : Term d) (v : Fin d→ℕ) (m : ℤ→Bool)
    (left_ : a.eval v+n.eval v≤U.eval v) (right_ : c.eval v+w.eval v≤U.eval v):
    FamilyFile.result (program n w a c U) (selection n w U) v m=
      Fields.bits (pair ⟨n.eval v,ResidueSlices.rawBits m (a.eval v) (n.eval v)⟩
        (ResidueSlices.rawBits m (c.eval v) (w.eval v))):=by
  let L:=ResidueInner.length_ n w
  let b:=ResidueVerdict.next U
  let f:=ResidueInner.digit n.up a.up c.up (ResidueSlices.index d)
  let marked_:ℤ→Bool:=Function.update m (U.eval v:ℤ) true
  let out:=rows 0 marked_ ((ResidueSlices.paint L b f).rows v)
  have old:agree (U.eval v) marked_ m:=by
    intro i hi
    exact Function.update_of_ne (by omega) ..
  have safe (i : ℕ) (hi : i<L.eval v):f.safe (extend v i) (U.eval v):=by
    apply ResidueInner.digit_safe n.up w.up a.up c.up (ResidueSlices.index d)
    · simpa only [Term.lifted] using left_
    · simpa only [Term.lifted] using right_
    · simpa only [L,ResidueInner.length_,ResidueVerdict.next,Term.plus,Term.eval,Bin.eval,
        Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last] using hi
  obtain ⟨values,kept⟩:=ResidueSlices.painted L b f v marked_
    (fun i hi=>(f.tree _).increase (show U.eval v≤b.eval v by change U.eval v≤U.eval v+1;omega) (safe i hi))
  have flag:out (U.eval v)=true:=by
    exact (kept _ (show U.eval v<b.eval v by change U.eval v<U.eval v+1;omega)).trans
      (by simp only [marked_,Function.update_self])
  have each (i : Fin (L.eval v)):
      out (b.eval v+i.val:ℕ)=
        (pair ⟨n.eval v,ResidueSlices.rawBits m (a.eval v) (n.eval v)⟩
          (ResidueSlices.rawBits m (c.eval v) (w.eval v))).2 i:=by
    apply (values i).trans
    apply ((f.tree _).congr_mem marked_ m (U.eval v) (safe i.val i.isLt) old).trans
    have evaluated:=ResidueInner.digit_value n.up a.up c.up (ResidueSlices.index d) (extend v i.val) m
    simp only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] at evaluated
    exact evaluated.trans (ResidueInner.pair_digit m (n.eval v) (w.eval v) (a.eval v) (c.eval v) i).symm
  unfold FamilyFile.result
  rw [program,Family.rows,Flat.rows_append,marked,pairs]
  exact complete out (U.eval v) (b.eval v) (L.eval v) _ flag each

#print axioms file
end Paper7.WordSimulation.MultiTape.PairOutput

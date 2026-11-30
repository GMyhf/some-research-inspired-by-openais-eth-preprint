import Paper7.WordMultiTapeCuboidReadOnly
import Paper7.CircuitLanguageFamilyFileEmission

/-! Flatten a fixed multi-track symbol bank into ordinary output pairs.
Each actual value bit receives a copy of its symbol's nonblank flag. -/
namespace Paper7.WordSimulation.MultiTape.OutputPairs
open CounterCode.Stmt.Emitter BooleanTree UniformTableau Interpreter Cuboid

def readBit (a : Fin B→Term d) (pos : Term d) (h : Fin B):Formula d:=.bit ((a h).plus pos)
def live (a : Fin B→Term d) (pos : Term d):Formula d:=
  Formula.oneOf ((List.finRange B).map (readBit a pos))
def selected (a : Fin B→Term d) (pos slot : Term d):Formula d:=
  Formula.oneOf ((List.finRange B).map (fun h=>.branch slot (.constant h.val) (readBit a pos h) (.fixed false)))

theorem read_value (a : Fin B→Term d) (pos : Term d) (h : Fin B) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (readBit a pos h).value v m=m ((a h).eval v+pos.eval v:ℕ):=rfl

theorem live_value (a : Fin B→Term d) (pos : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (live a pos).value v m=(List.finRange B).any (fun h=>m ((a h).eval v+pos.eval v:ℕ)):=by
  rw [live,Formula.one_value,List.any_map]
  rfl

theorem selected_value (a : Fin B→Term d) (pos slot : Term d) (v : Fin d→ℕ) (m : ℤ→Bool)
    (h : Fin B) (at_ : slot.eval v=h.val) :
    (selected a pos slot).value v m=m ((a h).eval v+pos.eval v:ℕ):=by
  apply Bool.eq_iff_iff.mpr
  simp only [selected,Formula.one_value,List.any_map,List.any_eq_true,List.mem_finRange,true_and,
    Function.comp_apply,branch_value,read_value,at_,Term.eval]
  constructor
  · rintro ⟨j,hit⟩
    by_cases same:h.val=j.val
    · have eq:h=j:=Fin.ext same
      subst j
      simpa only [if_pos rfl] using hit
    · simp only [if_neg same,Formula.value,Formula.tree,Expr.value,Bool.false_eq_true] at hit
  · intro yes
    exact ⟨h,by simpa only [if_pos rfl] using yes⟩

theorem live_safe (a : Fin B→Term d) (pos : Term d) (v : Fin d→ℕ) (U : ℕ)
    (bounds : ∀h,(a h).eval v+pos.eval v<U) : (live a pos).safe v U:=by
  apply (Formula.one_safe ..).mpr
  intro f mem
  obtain ⟨h,_,rfl⟩:=List.mem_map.mp mem
  exact bounds h

theorem selected_safe (a : Fin B→Term d) (pos slot : Term d) (v : Fin d→ℕ) (U : ℕ)
    (bounds : ∀h,(a h).eval v+pos.eval v<U) : (selected a pos slot).safe v U:=by
  apply (Formula.one_safe ..).mpr
  intro f mem
  obtain ⟨h,_,rfl⟩:=List.mem_map.mp mem
  exact branch_safe _ _ _ _ _ _ (bounds h) trivial

def raised (a : Fin B→Term d):Fin B→Term (d+3):=fun h=>(a h).up.up.up
def expression (a : Fin B→Term d):Formula (d+3):=
  .branch (column d) (.constant 0) (live (raised a) (tick d))
    (selected (raised a) (tick d) (level d))
def grid {B : ℕ} (U T : Term d) : Grid d:=⟨U,T,.constant B,.constant 2⟩
def end_ {B : ℕ} (U T : Term d):Term d:=U.plus (T.times (.constant (B*2)))
def family (a : Fin B→Term d) (U T : Term d):Family d:=
  ((table (grid (B:=B) U T) (expression a)).compile (end_ (B:=B) U T))
def result {B : ℕ} (bits : ℕ→ℕ→Bool) (t h j : ℕ):Bool:=
  if j=0 then (List.finRange B).any (fun i=>bits t i.val) else bits t h

theorem expression_safe (a : Fin B→Term d) (v : Fin d→ℕ) (t h j U : ℕ)
    (bounds : ∀i,(a i).eval v+t<U) : (expression a).safe (env v t h j) U:=by
  have lift_ (i : Fin B) : (raised a i).eval (env v t h j)=(a i).eval v:=Cuboid.raised ..
  have tick_ : (tick d).eval (env v t h j)=t:=(selections v t h j).1
  apply branch_safe
  · apply live_safe
    intro i
    rw [lift_,tick_]
    exact bounds i
  · apply selected_safe
    intro i
    rw [lift_,tick_]
    exact bounds i

theorem expression_value (a : Fin B→Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (bits : ℕ→ℕ→Bool)
    (t h j : ℕ) (hh : h<B) (cells : ∀i,m ((a i).eval v+t:ℕ)=bits t i.val) :
    (expression a).value (env v t h j) m=result (B:=B) bits t h j:=by
  have tick_ : (tick d).eval (env v t h j)=t:=(selections v t h j).1
  have level_ : (level d).eval (env v t h j)=h:=(selections v t h j).2.1
  have col_ : (column d).eval (env v t h j)=j:=(selections v t h j).2.2
  have lift_ (i : Fin B) : (raised a i).eval (env v t h j)=(a i).eval v:=Cuboid.raised ..
  rw [expression,branch_value,col_]
  change (if j=0 then _ else _)=_
  by_cases zero:j=0
  · rw [if_pos zero,result,if_pos zero,live_value]
    simp only [lift_,tick_,cells]
  · rw [if_neg zero,result,if_neg zero,selected_value _ _ _ _ _ ⟨h,hh⟩ level_,lift_,tick_]
    exact cells ⟨h,hh⟩

theorem written (a : Fin B→Term d) (U T : Term d) (v : Fin d→ℕ) (old : ℤ→Bool)
    (bits : ℕ→ℕ→Bool)
    (bounds : ∀t<T.eval v,∀h,(a h).eval v+t<U.eval v)
    (cells : ∀t<T.eval v,∀h,old ((a h).eval v+t:ℕ)=bits t h.val) :
    let out:=rows 0 old ((family a U T).rows v)
    (∀t<T.eval v,∀h<B,∀j<2,out (index (U.eval v) B 2 t h j)=result (B:=B) bits t h j) ∧
      agree (U.eval v) out old:=by
  apply independent (grid (B:=B) U T) (expression a) v (end_ (B:=B) U T) old (result (B:=B) bits)
  · simp only [stop,grid,end_,Term.plus,Term.eval,Bin.eval,Term.times_value]
    exact le_rfl
  · intro mem same t ht h hh j hj
    change t<T.eval v at ht
    change h<B at hh
    refine ⟨?_,?_⟩
    · apply expression_safe
      intro i
      exact (bounds t ht i).trans_le (show U.eval v ≤ index (U.eval v) B 2 t h j by unfold index;omega)
    · apply expression_value a v mem bits t h j hh
      intro i
      exact (same _ (bounds t ht i)).symm.trans (cells t ht i)

#print axioms written
end Paper7.WordSimulation.MultiTape.OutputPairs

import Paper7.NativePhysicalStreamSource
import Paper7.NativePhysicalGraphBytes
import Paper7.NativePhysicalExponentWords

/-! Fixed literal matching and nonzero tests read real bounded binary
fields. The six-bit alphabet test is a single fixed finite formula. -/
noncomputable section
namespace Paper7.NativeLiteralField
open NativeBinary NativePhysicalSlots.Stream CircuitEncoding.Code
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
attribute [local instance] Classical.propDecidable

def matching {k:ℕ}:List Bool→Term k→Rel k
  | [],_=>yes
  | b::bs,a=>.and (if b then .read a else .not (.read a)) (matching bs (a.plus (.constant 1)))

theorem matching_ (bs:List Bool) (a:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (room:a.eval v+bs.length≤C):
    (matching bs a).holds v m C↔view m (a.eval v) bs.length=bs:=by
  induction bs generalizing a with
  | nil=>simp only [matching,yes,Rel.holds,Test.holds,Term.eval,view,List.length_nil]
  | cons b bs ih=>
    have tail:((a.plus (.constant 1)).eval v)+bs.length≤C:=by
      change a.eval v+1+bs.length≤C
      simp only [List.length_cons] at room
      omega
    have inside:a.eval v<C:=by simp only [List.length_cons] at room;omega
    simp only [matching,Rel.holds,ih _ tail,List.length_cons,view,List.cons.injEq]
    cases b <;> simp [Rel.holds,inside,Term.plus,Term.eval,Bin.eval]

def alternatives (rs:List (Rel k)):Rel k:=rs.foldr Rel.or no
theorem alternatives_ (rs:List (Rel k)) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ):
    (alternatives rs).holds v m C↔∃r∈rs,r.holds v m C:=by
  induction rs with
  | nil=>simp [alternatives,no,yes,Rel.holds,Test.holds]
  | cons r rs ih=>simpa only [alternatives,List.foldr_cons,Rel.holds,List.mem_cons,exists_eq_or_imp] using or_congr Iff.rfl ih

def symbol (a g:Term k):Rel k:=alternatives ((List.range 64).map
  (fun q=>.and (.pure_ (.eq g (.constant q))) (matching (field 6 q) a)))

theorem field_injective (w x y:ℕ) (hx:x<2^w) (hy:y<2^w):field w x=field w y↔x=y:=by
  refine ⟨?_,fun h=>congrArg _ h⟩
  intro h
  have bits:=List.ofFn_inj.mp h
  have value:=congrArg FiniteThreshold.number bits
  simpa only [FiniteThreshold.number_digits w x hx,FiniteThreshold.number_digits w y hy] using value

theorem symbol_ (a g:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (z:Fin 64)
    (room:a.eval v+6≤C) (raw:view m (a.eval v) 6=field 6 z.val):
    (symbol a g).holds v m C↔z.val=g.eval v:=by
  rw [symbol,alternatives_]
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨r,⟨q,hq,rfl⟩,hit⟩
    change g.eval v=q ∧ (matching (field 6 q) a).holds v m C at hit
    have eq:field 6 z.val=field 6 q:=by
      have value:=(matching_ (field 6 q) a v m C (by rwa [field_length])).mp hit.2
      rwa [field_length,raw] at value
    exact ((field_injective 6 z.val q z.isLt hq).mp eq).trans hit.1.symm
  · intro eq
    refine ⟨_,⟨z.val,z.isLt,rfl⟩,?_⟩
    change g.eval v=z.val ∧ _
    refine ⟨eq.symm,(matching_ (field 6 z.val) a v m C (by rwa [field_length])).mpr ?_⟩
    rwa [field_length]

def nonzero (a w:Term k):Rel k:=.ex w (.read (a.up.plus index))
theorem nonzero_ (a w:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (room:a.eval v+w.eval v≤C):
    (nonzero a w).holds v m C↔view m (a.eval v) (w.eval v)≠List.replicate (w.eval v) false:=by
  have meaning:(nonzero a w).holds v m C↔∃i<w.eval v,m (a.eval v+i:ℕ)=true:=by
    change (∃i<w.eval v,(a.up.plus index).eval (extend v i)<C ∧ _)↔_
    simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
    constructor
    · rintro ⟨i,hi,_,hit⟩;exact ⟨i,hi,hit⟩
    · rintro ⟨i,hi,hit⟩;exact ⟨i,hi,by omega,hit⟩
  rw [meaning]
  constructor
  · rintro ⟨i,hi,hit⟩ empty
    have raw:view m (a.eval v) (w.eval v)=List.ofFn (fun _:Fin (w.eval v)=>false):=by simpa using empty
    have bit:=view_field m _ _ _ raw ⟨i,hi⟩
    rw [hit] at bit
    contradiction
  · intro positive
    by_contra no
    apply positive
    rw [view_ofFn]
    have all_:(fun j:Fin (w.eval v)=>m (a.eval v+j.val:ℕ))=(fun _=>false):=by
      funext j
      apply Bool.eq_false_iff.mpr
      intro hit
      exact no ⟨j.val,j.isLt,hit⟩
    rw [all_,List.ofFn_const]

theorem number_nonzero (a w:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C x:ℕ)
    (room:a.eval v+w.eval v≤C) (fit:x<2^(w.eval v))
    (raw:view m (a.eval v) (w.eval v)=(BitStream.low (w.eval v) x []).reverse):
    (nonzero a w).holds v m C↔x≠0:=by
  rw [nonzero_ a w v m C room,raw,UniversalGenerator.big_list _ _ fit]
  have zero:field (w.eval v) 0=List.replicate (w.eval v) false:=
    (UniversalGenerator.big_list _ _ (Nat.two_pow_pos _)).symm.trans (NativePhysicalSlots.File.zero_field _)
  rw [←zero]
  exact not_congr (field_injective _ x 0 fit (Nat.two_pow_pos _))

end Paper7.NativeLiteralField
#print axioms Paper7.NativeLiteralField.symbol_
#print axioms Paper7.NativeLiteralField.number_nonzero

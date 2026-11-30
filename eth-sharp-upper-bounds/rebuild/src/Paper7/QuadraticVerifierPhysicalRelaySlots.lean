import Paper7.QuadraticVerifierPhysicalRelayEvents

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CircuitLanguages CircuitLanguages.Relativized CircuitLanguages.Preparation.CountCompiler
open CompactOutput QuerySegments WitnessFields

def digit (high : Bool) (e : Event):Bool:=if high then second e else first e
def headField (N p : Term k) (b : Bool):Field k:=
  append (lit [digit b (.data false)]) (WitnessFields.fill (N.minus p) (digit b .dimension))
def bodyField (N S p r : Term k) (b : Bool):Field k:=
  let D:=N.minus p;let src:=rowAt D (lastBank D S (Layout.gaussT N S p)) r
  append (lit [digit b .rank]) (if b then Exhaust.rawField src (widthT D) else WitnessFields.fill (widthT D) true)

theorem header (N p : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (b : Bool):
    Fits (headField N p b) v m ((Event.data false::List.replicate (N.eval v-p.eval v) .dimension).map (digit b)):=by
  simpa only [headField,Term.minus,Term.eval,Bin.eval,List.map_cons,List.map_replicate,List.singleton_append] using
    appended (literal [digit b (.data false)] v m) (filled (N.minus p) (digit b .dimension) v m)

theorem body (N S p r : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (b : Bool):
    Fits (bodyField N S p r b) v m ((Event.rank::(Layout.rowWord m (N.eval v) (S.eval v) (p.eval v)
      (N.eval v-p.eval v) (r.eval v)).map .data).map (digit b)):=by
  let D:=N.minus p;let src:=rowAt D (lastBank D S (Layout.gaussT N S p)) r
  let n:=N.eval v;let s:=S.eval v;let t:=p.eval v;let d:=n-t;let row:=Layout.rowWord m n s t d (r.eval v)
  have len:row.length=polyCells d:=List.length_ofFn
  have address:src.eval v=Layout.result n s t d+r.eval v*polyCells d:=by
    rw [row_value,lastBank_eq,Layout.gauss_eq];rfl
  have dim:(widthT D).eval v=polyCells d:=width_value D v
  have source:Fits (Exhaust.rawField src (widthT D)) v m row:=by
    refine ⟨dim.trans len.symm,?_⟩;intro i hi;change m (src.eval v+i.eval v:ℕ)=_
    simp only [address,row,Layout.rowWord,List.getElem_ofFn]
  cases b with
  | false=>
    have ones:(row.map Event.data).map (digit false)=List.replicate row.length true:=by
      induction row with
      | nil=>rfl
      | cons x xs h=>change true::(xs.map Event.data).map (digit false)=true::List.replicate xs.length true;rw [h]
    change Fits (append _ (WitnessFields.fill (widthT D) true)) v m (digit false .rank::(row.map .data).map (digit false))
    rw [ones,len,←dim];exact appended (literal _ v m) (filled _ true v m)
  | true=>
    have same:(row.map Event.data).map (digit true)=row:=by change (row.map Event.data).map second=row;simp [List.map_map,Function.comp_def,second]
    change Fits (append _ (Exhaust.rawField src (widthT D))) v m (digit true .rank::(row.map .data).map (digit true))
    rw [same];exact appended (literal _ v m) source

def record (N S p r j : Term k) (b : Bool):Slot k:=
  branch r (.constant 0)
    (CompactOutput.choose (Layout.bad N S p) (WitnessRows.slot (lit (invalid.map (digit b))) j) (WitnessRows.slot (headField N p b) j))
    (CompactOutput.choose (Layout.bad N S p) skip (CompactOutput.choose (Layout.selectedData N S p (r.minus (.constant 1)))
      (WitnessRows.slot (bodyField N S p (r.minus (.constant 1)) b) j) skip))

theorem record_bit (N S p r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (b : Bool):
    (record N S p r j b).see v m=((bucket m (N.eval v) (S.eval v) (p.eval v) (N.eval v-p.eval v) (r.eval v)).map (digit b))[j.eval v]?:=by
  cases idx:r.eval v with
  | zero=>
    rw [record,see_branch,idx,show (Term.constant (k:=k) 0).eval v=0 from rfl,if_pos rfl,see_choose,Layout.bad_value]
    cases bad:Layout.rejected m (N.eval v) (S.eval v) (p.eval v)
    · simp only [Bool.false_eq_true,if_false,bucket,bad]
      exact WitnessRows.slot_value _ _ v m (header N p v m b) j
    · simp only [if_true,bucket,bad]
      exact WitnessRows.slot_value _ _ v m (literal _ v m) j
  | succ u=>
    have sub:(r.minus (.constant 1)).eval v=u:=by change r.eval v-1=u;omega
    rw [record,see_branch,idx,show (Term.constant (k:=k) 0).eval v=0 from rfl,if_neg (by exact Nat.succ_ne_zero _),see_choose,Layout.bad_value]
    cases bad:Layout.rejected m (N.eval v) (S.eval v) (p.eval v)
    · simp only [Bool.false_eq_true,if_false,see_choose,Layout.selected_data,sub,bucket,bad]
      cases yes:Layout.wanted m (N.eval v) (S.eval v) (p.eval v) u
      · simp [see_skip]
      · simp only [if_true]
        simpa only [sub] using WitnessRows.slot_value _ _ v m (body N S p (r.minus (.constant 1)) v m b) j
    · simp [see_skip,bucket,bad]

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.record_bit


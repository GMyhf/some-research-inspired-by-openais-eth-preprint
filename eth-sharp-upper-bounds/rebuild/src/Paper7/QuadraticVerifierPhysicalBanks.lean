import Paper7.QuadraticVerifierPhysicalMarkers

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter

def lastBank (N S base : Term k):=base.plus (S.times (S.times (widthT N)))
theorem lastBank_eq (N S base : Term k) (v : Fin k→ℕ):(lastBank N S base).eval v=
    base.eval v+S.eval v*(S.eval v*polyCells (N.eval v)):=by simp only [lastBank,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value]
theorem scratch_eq (N S base : Term k) (v : Fin k→ℕ):(scratch N S base).eval v=
    base.eval v+(S.eval v+1)*(S.eval v*polyCells (N.eval v)):=by
  simp only [scratch,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value]

theorem gauss_banks (N S src base : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (qs : List (Poly n))
    (dim:N.eval v=n) (size:S.eval v=qs.length) (fit:src.eval v+qs.length*polyCells n≤base.eval v)
    (initial:Bank old (base.eval v) (src.eval v) qs):
    let out:=rows 0 old ((machineRows N S src base).rows v)
    let e:=sortedRows qs.length qs
    Bank out ((scratch N S base).eval v) ((lastBank N S base).eval v) e ∧
    Bank out ((scratch N S base).eval v) (src.eval v) qs ∧ agree (base.eval v) out old:=by
  let s:=qs.length;let P:=polyCells n;let G:=base.eval v
  let out:=rows 0 old ((machineRows N S src base).rows v);let e:=sortedRows qs.length qs
  have compiled:=tabulated N S src base v old (entry qs) dim (size ▸ fit) (by
    intro r hr j hj;have r_:r<qs.length:=hr.trans_eq size
    simpa only [entry,List.getElem?_eq_getElem r_,Option.getD_some] using (initial ⟨r,r_⟩ j hj).2)
  have len:e.length=s:=row_count _ _ le_rfl
  have W:(scratch N S base).eval v=G+(s+1)*(s*P):=by rw [scratch_eq,dim,size]
  have B:(lastBank N S base).eval v=G+s*(s*P):=by rw [lastBank_eq,dim,size]
  have before:base.eval v≤(scratch N S base).eval v:=by rw [W];exact Nat.le_add_right .. 
  refine ⟨?_,lift_bank initial (fun i h=>(compiled.2 i h).symm) before,compiled.2⟩
  intro i j hj
  have ir:i.val<s:=i.isLt.trans_eq len
  have room:=level_end G s P s i.val j ir hj
  have byte:=compiled.1 s (by rw [size]) i.val (by rw [size];exact ir) j hj
  have model:=final_row qs i.val ir
  have hidx:i.val<e.length:=i.isLt
  have decoded:entry e i.val=e[i.val]:=by rw [entry,List.getElem?_eq_getElem (l:=e) hidx];rfl
  rw [size] at byte
  refine ⟨?_,?_⟩
  · rw [B,W];exact room
  · rw [B];exact byte.trans (congrArg (fun p=>Tape.atCell p j) (model.trans decoded))

def childRows (E qs : List (Poly (n+1))):List (Poly n):=
  qs.map (fun q=>(chosen E).elim (zero n) (fun pair=>replace (affinePart E[pair.1.val]) pair.2 q))

theorem zero_bit (j : ℕ):Tape.atCell (zero n) j=false:=by
  unfold Tape.atCell;split_ifs <;>simp [zero,Tape.bit]

theorem child_read (E qs : List (Poly (n+1))) (i : Fin qs.length) (j : ℕ):
    childByte E qs[i.val] j=Tape.atCell ((childRows E qs)[i.val]'(by simp [childRows])) j:=by
  have commute (o : Option (Fin E.length × Fin (n+1))) (q : Poly (n+1)) :
      o.elim false (fun x=>Tape.atCell (replace (affinePart E[x.1.val]) x.2 q) j)=
        Tape.atCell (o.elim (zero n) (fun x=>replace (affinePart E[x.1.val]) x.2 q)) j:=by
    cases o with
    | none=>exact (zero_bit j).symm
    | some a=>rfl
  simpa only [childRows,List.getElem_map,childByte] using commute (chosen E) qs[i.val]

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.gauss_banks


import Paper7.QuantumGateStepBanks

/-! A parsed chronological record advances the original numerical
matrix of each wire. Every slot preceding this particular record and
wire remains readable, including all previously closed segments. -/
namespace Paper7.QuantumGateStepBanks
open QuantumGates QuantumCyclotomic QuantumSegments QuantumPolynomial QuantumGateLiterals QuantumMatrixBlocks
open QuantumCircuit QuantumGateBytes QuantumCircuitFile NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def advance (g:Gate n) (u:Fin n) (A:Matrix2 Word):Matrix2 Word:=match g with
 | .single i s=>if u=i then comp (single s) A else A
 | .double i j _ _=>if u=i ∨ u=j then ident else A
theorem step (w d old op j l r:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (first_:Bool) (g:Gate n) (u:Fin n) (B:Matrix2 Word)
    (readOp:op.eval v=tag g) (target:j.eval v=u.val) (left_:l.eval v=left g) (right_:r.eval v=right g)
    (initial:if first_ then B=ident else old.eval v+16*w.eval v≤d.eval v ∧ Holds (w.eval v) (old.eval v) m B):
    let q:=rows 0 m ((program w d old op j l r first_).rows v)
    agree (d.eval v) q m ∧ Holds (w.eval v) ((output w d).eval v) q (advance g u B):=by
  let W:=w.eval v;let D:=d.eval v;let U:=idBank w d;let q:=gateSeed w d;let A:=gateBank w d
  let dst:=output w d;let b:=if first_ then U else old
  let m1:=rows 0 m ((generate idNumbers w d 16).rows v)
  let m2:=rows 0 m1 ((select_ op (catalog w q)).rows v)
  obtain ⟨base1,base2,base3,base4⟩:=offsets w d v
  change U.eval v=D+W at base1;change q.eval v=D+17*W at base2
  change A.eval v=D+18*W at base3;change dst.eval v=D+82*W at base4
  obtain ⟨keep,identity⟩:=id_phase w d v m
  have seed:b.eval v+16*W≤q.eval v ∧ Holds W (b.eval v) m1 B:=by
    cases first_ with
    | false=>
      obtain ⟨safe,data_⟩:=initial
      exact ⟨safe.trans (by omega),below W _ D m m1 B data_ keep safe⟩
    | true=>
      change B=ident at initial;subst B
      exact ⟨by change U.eval v+16*W≤q.eval v;omega,identity⟩
  have boundsA:A.eval v+16*W≤dst.eval v:=by omega
  have boundsU:U.eval v+16*W≤q.eval v:=by omega
  have qd:q.eval v≤dst.eval v:=by omega
  have preserved (later:agree (q.eval v) m2 m1):Holds W (b.eval v) m2 B ∧ Holds W (U.eval v) m2 ident:=
    ⟨below W _ _ _ _ B seed.2 later seed.1,below W _ _ _ _ ident identity later boundsU⟩
  have past (later:agree (q.eval v) m2 m1) (m3:ℤ→Bool) (last_:agree (dst.eval v) m3 m2):agree D m3 m:=
    fun a ha=>(last_ a (ha.trans_le (by omega))).trans ((later a (ha.trans_le (by omega))).trans (keep a ha))
  simp only [program,Family.rows,rows_append]
  cases g with
  | single t s=>
    have code:op.eval v=singleTag s:=readOp
    obtain ⟨later,table⟩:=gate_phase w q op v m1 s code
    have sb:op.eval v-6=0:=by rw [code];cases s <;>decide
    have h: j.eval v=l.eval v ↔u=t:=by rw [target,left_];exact Fin.val_inj
    change _ ∧ Holds W (dst.eval v) (rows 0 m2 (if op.eval v-6=0 then (if j.eval v=l.eval v then (prod w A b dst).rows v else (move w b dst).rows v) else _)) _
    by_cases eq:u=t
    · simp only [choose,Family.rows,Term.minus,Term.eval,Bin.eval,if_pos sb,if_pos (h.mpr eq),advance,if_pos eq]
      obtain ⟨save,answer⟩:=multiplied w A b dst v m2 (single s) B boundsA (seed.1.trans qd) table (preserved later).1
      exact ⟨past later _ save,answer⟩
    · simp only [choose,Family.rows,Term.minus,Term.eval,Bin.eval,if_pos sb,if_neg (mt h.mp eq),advance,if_neg eq]
      obtain ⟨save,answer⟩:=moved w b dst v m2 B (seed.1.trans qd) (preserved later).1
      exact ⟨past later _ save,answer⟩
  | double t a ne g=>
    have code:op.eval v=doubleTag g:=readOp
    have later:= (literal₂ op w q g v m1 code).1
    have sb:¬op.eval v-6=0:=by rw [code];cases g <;>decide
    have lh:j.eval v=l.eval v↔u=t:=by rw [target,left_];exact Fin.val_inj
    have rh:j.eval v=r.eval v↔u=a:=by rw [target,right_];exact Fin.val_inj
    obtain ⟨hold,fromId⟩:=moved w U dst v m2 ident (boundsU.trans qd) (preserved later).2
    obtain ⟨safe,fromOld⟩:=moved w b dst v m2 B (seed.1.trans qd) (preserved later).1
    by_cases x:u=t
    · simp only [choose,Family.rows,Term.minus,Term.eval,Bin.eval,if_neg sb,if_pos (lh.mpr x),advance,if_pos (Or.inl x)]
      exact ⟨past later _ hold,fromId⟩
    · by_cases y:u=a
      · simp only [choose,Family.rows,Term.minus,Term.eval,Bin.eval,if_neg sb,if_neg (mt lh.mp x),if_pos (rh.mpr y),advance,if_pos (Or.inr y)]
        exact ⟨past later _ hold,fromId⟩
      · simp only [choose,Family.rows,Term.minus,Term.eval,Bin.eval,if_neg sb,if_neg (mt lh.mp x),if_neg (mt rh.mp y),advance,if_neg (not_or.mpr ⟨x,y⟩)]
        exact ⟨past later _ safe,fromOld⟩
#print axioms step
end Paper7.QuantumGateStepBanks

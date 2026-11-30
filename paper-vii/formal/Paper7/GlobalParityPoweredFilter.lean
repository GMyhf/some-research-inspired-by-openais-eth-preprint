import Paper7.GlobalParityPowerDot

/-! The original public base, public binary dual and private exponent
are on one input tape. The fixed program constructs the tower table,
runs every exponent step and writes exactly the prescribed filter bit. -/
noncomputable section
namespace Paper7.GlobalParityFieldArithmetic
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerPower GlobalParityTowerWords GlobalParityFieldMachine
open QuadraticVerifier.RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def resultAt (M B len:Term k):Term k:=(slot (afterTable B M) M len).plus M
def filterCode (M A b src len B:Term k):Family k:=
  let q:=afterTable B M
  let last:=slot q M len
  .seq (circuit B M) (.seq (powered B M A src q len) ((dotP M b last).program (resultAt M B len)))
theorem filtered (i:ℕ) (M A b src len B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (size:M.eval v=width i)
    (z:(tower i).K) (u:Word i) (w:List Bool) (count:len.eval v=w.length)
    (ar:A.eval v+width i≤B.eval v) (br:b.eval v+width i≤B.eval v) (wr:src.eval v+w.length≤B.eval v)
    (hz:Holds i (A.eval v) m z) (hb:view m (b.eval v) (width i)=dualBits u)
    (hw:∀j:Fin w.length,m (src.eval v+j.val:ℕ)=w[j.val]):
    let out:=rows 0 m ((filterCode M A b src len B).rows v)
    agree (B.eval v) out m ∧ out ((resultAt M B len).eval v)=bit (dual i u (z^exponent w.reverse)):=by
  let q:=afterTable B M;let last:=slot q M len;let answer:=resultAt M B len
  let m1:=rows 0 m ((circuit B M).rows v)
  let m2:=rows 0 m1 ((powered B M A src q len).rows v)
  have first_:=known i B M v m size
  have bq:B.eval v≤q.eval v:=by rw [room];change B.eval v≤B.eval v+_;omega
  have ql:q.eval v≤last.eval v:=Nat.le_add_right .. 
  have da:answer.eval v=last.eval v+width i:=by change last.eval v+M.eval v=_;rw [size]
  have zz:=moved i (A.eval v) (B.eval v) m m1 first_.1 ar z hz
  have src_ (j:Fin w.length):m1 (src.eval v+j.val:ℕ)=w[j.val]:=(first_.1 _ (by omega)).trans (hw j)
  have p:=power_scan i B M A src q len v m1 size z w count (ar.trans bq) (wr.trans bq) zz src_ first_.2
  have kept:agree (B.eval v) m2 m:=fun j hj=>(p.1 j (hj.trans_le bq)).trans (first_.1 j hj)
  have bv:= (below_view m m2 (B.eval v) (b.eval v) (width i) kept br).trans hb
  have actual:=dot_bit i M b last v m2 (answer.eval v) size u _ bv p.2 (by omega) (by omega)
  obtain ⟨ans,old⟩:=(dotP M b last).exec answer v m2 (answer.eval v) le_rfl actual.1 m2 (fun _ _=>rfl)
  simp only [filterCode,Family.rows,rows_append]
  exact ⟨fun j hj=>(old j (by omega)).trans (kept j hj),ans.trans actual.2⟩
#print axioms filtered
end Paper7.GlobalParityFieldArithmetic
end

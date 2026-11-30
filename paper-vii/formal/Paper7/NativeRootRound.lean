import Paper7.NativeRootCandidate
import Paper7.NativeAKSRootPrefix
import Paper7.AlgebraPermissionDivisionBits
import Paper7.NativeBinaryMux

namespace Paper7.NativeRootMachine
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def powerAt (w c:Term h):Term h:=(carryAt w c).plus (.constant 4)
def comparisonAt (w c:Term h):Term h:=(powerAt w c).plus w
def selectionAt (w c:Term h):Term h:=(comparisonAt w c).plus (.constant 3)
def resultAt (w c:Term h):Term h:=(selectionAt w c).plus ((Term.constant 2).times w)
def round (w k j n c:Term h):Family h:=
  .seq (candidate w j c)
    (.seq (NativeWordNaturalPower.program w k (candidateAt w c) (powerAt w c) (comparisonAt w c))
      (.seq (lessTemplate w n (powerAt w c) (comparisonAt w c))
        (muxTemplate w c (candidateAt w c) (comparisonAt w c) (selectionAt w c))))

theorem result_value (w c:Term h) (v:Fin h→ℕ):
    (resultAt w c).eval v=c.eval v+6*w.eval v+7:=by
  simp only [resultAt,selectionAt,comparisonAt,powerAt,carryAt,candidateAt,bitAt,
    Term.plus,Term.eval,Bin.eval,Term.times_value]
  omega

theorem rounded (w k j n c:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N x:ℕ)
    (nf:n.eval v+w.eval v≤c.eval v) (nfit:N<2^w.eval v)
    (powerFit:(x+2^j.eval v)^k.eval v<2^w.eval v)
    (nn:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N [])
    (raw:view m (c.eval v) (w.eval v)=BitStream.low (w.eval v) x []):
    let out:=rows 0 m ((round w k j n c).rows v)
    (∀i:ℕ,i<c.eval v → out i=m i) ∧
      view out ((resultAt w c).eval v) (w.eval v)=
        BitStream.low (w.eval v) (NativeAKS.rootNext N (k.eval v) (j.eval v) x) []:=by
  have cv:(candidateAt w c).eval v=c.eval v+2*w.eval v:=by
    simp only [candidateAt,bitAt,Term.plus,Term.eval,Bin.eval];omega
  have pv:(powerAt w c).eval v=(candidateAt w c).eval v+w.eval v+4:=rfl
  have qv:(comparisonAt w c).eval v=(powerAt w c).eval v+w.eval v:=rfl
  have sv:(selectionAt w c).eval v=(comparisonAt w c).eval v+3:=rfl
  have rv:(resultAt w c).eval v=(selectionAt w c).eval v+2*w.eval v:=by
    simp only [resultAt,Term.plus,Term.eval,Bin.eval,Term.times_value]
  let s:=rows 0 m ((candidate w j c).rows v)
  let t:=rows 0 s ((NativeWordNaturalPower.program w k (candidateAt w c) (powerAt w c) (comparisonAt w c)).rows v)
  let u:=rows 0 t (lessRows (w.eval v) (n.eval v) ((powerAt w c).eval v) ((comparisonAt w c).eval v))
  have first:=candidate_written w j c v m x raw
  have power:=NativeWordNaturalPower.powered w k (candidateAt w c) (powerAt w c) (comparisonAt w c) v s
    (x+2^j.eval v) (by omega) (by rw [qv]) first.2
  have old:∀i:ℕ,i<c.eval v+w.eval v → t i=m i:=
    fun i hi=>(power.1 i (by omega)).trans (first.1 i hi)
  have nnow:view t (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view m t (c.eval v+w.eval v) _ _ old (by omega)).trans nn
  have compare:=less_value (w.eval v) (n.eval v) ((powerAt w c).eval v) ((comparisonAt w c).eval v)
    N ((x+2^j.eval v)^k.eval v) t (by omega) (by rw [qv]) nfit powerFit nnow power.2
  change u ((comparisonAt w c).eval v)=decide (N<(x+2^j.eval v)^k.eval v) at compare
  have cmpOld:∀i:ℕ,i<(comparisonAt w c).eval v → u i=t i:=
    PermissionDivisionBits.less_old _ _ _ _ t (by omega) (by rw [qv])
  have xnow:view u (c.eval v) (w.eval v)=BitStream.low (w.eval v) x []:=
    ((below_view t u ((comparisonAt w c).eval v) _ _ cmpOld (by omega)).trans
      (below_view m t (c.eval v+w.eval v) _ _ old le_rfl)).trans raw
  have canNow:view u ((candidateAt w c).eval v) (w.eval v)=BitStream.low (w.eval v) (x+2^j.eval v) []:=
    ((below_view t u ((comparisonAt w c).eval v) _ _ cmpOld (by omega)).trans
      (below_view s t ((powerAt w c).eval v) _ _ power.1 (by omega))).trans first.2
  have select:=mux_value (w.eval v) (c.eval v) ((candidateAt w c).eval v)
    ((comparisonAt w c).eval v) ((selectionAt w c).eval v) u (by omega) (by omega) (by omega)
  rw [compare,xnow,canNow] at select
  have answer: (if decide (N<(x+2^j.eval v)^k.eval v) then BitStream.low (w.eval v) x []
      else BitStream.low (w.eval v) (x+2^j.eval v) [])=
      BitStream.low (w.eval v) (NativeAKS.rootNext N (k.eval v) (j.eval v) x) []:=by
    unfold NativeAKS.rootNext
    by_cases yes:(x+2^j.eval v)^k.eval v≤N
    · simp [yes,show ¬N<(x+2^j.eval v)^k.eval v by omega]
    · simp [yes,show N<(x+2^j.eval v)^k.eval v by omega]
  simp only [round,Family.rows,rows_append,less_template,mux_template]
  rw [rv]
  exact ⟨fun i hi=>(mux_old _ _ _ _ _ u i (by omega)).trans
    ((cmpOld i (by omega)).trans (old i (by omega))),select.trans answer⟩

end Paper7.NativeRootMachine
#print axioms Paper7.NativeRootMachine.rounded

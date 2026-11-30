import Paper7.CircuitOracleCompactWorkspace

namespace Paper7.CircuitLanguages.Relativized.CompactMemory
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter CompactWords
open Preparation.ResidueDigits PermissionUniversalPascal
variable {k n B : ℕ} {raw m : ℤ→Bool} {N : Term k} {v : Fin k→ℕ}

theorem source_digits (h:Ready raw m n B) (p W : ℕ) (bound:(p+W+1)*3+2≤flagBase n):digits m p W=digits raw p W:=by
  funext j;apply h.prefix_;have hj:=j.isLt;omega

theorem source_num (h:Ready raw m n B) (p W : ℕ) (bound:(p+W+1)*3+2≤flagBase n):CompactWords.num m p W=CompactWords.num raw p W:=
  congrArg FiniteThreshold.number (source_digits h p W bound)
theorem public_value (h:Ready raw m (N.eval v) B) (q d : Term k) (qn:q.eval v≤bits (N.eval v)+1) (dn:d.eval v≤bits (N.eval v)):
    ((publicWord N q).bit d).value v m=(q.eval v).testBit (d.eval v):=by
  apply label_bit
  intro nz;rw [place_eval];exact h.numbers _ qn _ dn nz
theorem public_reads (h:Ready raw m (N.eval v) B) (q : Term k) (D : ℕ) (qn:q.eval v≤bits (N.eval v)+1) (dn:D≤bits (N.eval v)+1):
    CompactNumbers.Reads (publicWord N q) v m D (q.eval v):=by
  intro i hi
  have one:=public_value h q (.constant i) qn (by change i≤bits (N.eval v);omega)
  simpa only [CompactNumbers.Reader.read] using one
theorem public_fit (N q : Term k) (v : Fin k→ℕ) (D : ℕ) (qn:q.eval v≤bits (N.eval v)+1) (dn:D≤bits (N.eval v)+1):
    (publicWord N q).Fits v D (end_ (N.eval v)):=by
  let w:=bits (N.eval v)
  have ok:=in_array w 1 w (q.eval v-1) 1 (by change q.eval v≤w+1 at qn;omega) le_rfl
  change (publicAt N q).eval v+D≤_
  rw [place_eval];dsimp [place_,end_];dsimp [w] at ok;omega
theorem original_reads (h:Ready raw m (N.eval v) B) (p W : Term k) (inside:(p.eval v+W.eval v+1)*3+2≤flagBase (N.eval v)):
    CompactNumbers.Reads (.field p W) v m (W.eval v) (CompactWords.num raw (p.eval v) (W.eval v)):=by
  intro i hi;rw [CompactNumbers.field_value p W v m i hi,source_num h _ _ inside]

def flagBit (N p : Term k):Formula k:=.bit ((flags N).plus p)
def rankBit (N t q : Term k):Formula k:=.bit (CompactRank.addr (ranks N) N t q)
theorem flag_value (h:Ready raw m (N.eval v) B) (p : Term k) (pos:p.eval v<N.eval v):
    (flagBit N p).value v m=flag raw B (p.eval v):=by
  rw [flagBit,UniformTableau.bit_value];change m ((flags N).eval v+p.eval v:ℕ)=_
  rw [(layout N v).1];exact h.first_ _ pos
theorem rank_value (h:Ready raw m (N.eval v) B) (t q : Term k) (ht:t.eval v≤N.eval v) (hq:q.eval v≤N.eval v):
    (rankBit N t q).value v m=decide (CompactRank.count (flag raw B) (t.eval v)=q.eval v):=by
  rw [rankBit,UniformTableau.bit_value,CompactRank.address,(layout N v).2.1]
  exact h.prefixRanks _ ht _ hq

end Paper7.CircuitLanguages.Relativized.CompactMemory
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.public_value
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.rank_value




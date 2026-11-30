import Paper7.CircuitOracleCompactPublicCompare
import Paper7.CircuitOracleCompactRoutedBit

namespace Paper7.CircuitLanguages.Relativized.CompactMemory
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords PermissionUniversalPascal Gates Counter.MarkScan

def pick (N : Term k) (check F : Formula (k+1)):Formula k:=.any (inc N) (Formula.binary (· && ·) check F)
theorem pick_value (N : Term k) (check F : Formula (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) (a : ℕ)
    (bound:a≤N.eval v) (one:∀j≤N.eval v,check.value (extend v j) m=true↔j=a):
    (pick N check F).value v m=F.value (extend v a) m:=by
  apply Bool.eq_iff_iff.mpr
  simp only [pick,Formula.any_value,List.any_eq_true,List.mem_range,inc_eval,Formula.binary_value,Bool.and_eq_true]
  constructor
  · rintro ⟨j,lo,hit,data⟩;exact (one j (by omega)).mp hit ▸ data
  · exact fun yes=>⟨a,by omega,(one a bound).mpr rfl,yes⟩

def gateField (b : Term k):=(b.plus (.constant 1)).plus b
def frame (N : Term k) (body : Formula (k+3)):Formula k:=
  pick N (headerTest (index_ k))
    (pick N.up (equalPublic N.up.up (gateField (index_ k).up) (index_ k).up (index_ (k+1)))
      (pick N.up.up (rankBit N.up.up.up N.up.up.up (index_ (k+2))) body))

theorem header_value_ (c : Circuit w) (N b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (H:InputState c (N.eval v) m) (bn:b.eval v≤N.eval v):
    (headerTest b).value v m=true↔b.eval v=CircuitEncoding.Code.width w c.gates:=by
  let raw:=memory (entries c)
  have safe: (headerTest b).safe v (flagBase (N.eval v)):=header_safe b v _ (by unfold flagBase;omega)
  have same: (headerTest b).value v m=(headerTest b).value v raw:=((headerTest b).tree v).congr_mem m raw _ safe H.memory_.prefix_
  rw [same,header_iff]
  exact ⟨fun h=>unique_width raw h (raw_width c),fun eq=>eq ▸ raw_width c⟩

theorem chosen (c : Circuit w) (N : Term k) (F : Formula (k+3)) (v : Fin k→ℕ) (m : ℤ→Bool) (H:InputState c (N.eval v) m):
    (frame N F).value v m=F.value (extend (extend (extend v (CircuitEncoding.Code.width w c.gates)) c.gates) (names c).length) m:=by
  let B:=CircuitEncoding.Code.width w c.gates
  let g:=c.gates
  let u:=(names c).length
  let V:=extend v B
  let W:=extend V g
  have bound:=H.bounds
  have hdr:3*B+1≤N.eval v:=by
    apply le_trans _ H.enough
    change 3*B+1≤(plainCells .literal (Counter.MarkScan.header B w c.gates)++_).length
    simp only [List.length_append,plainCells,List.length_map,Counter.MarkScan.header,Fields.unary,List.length_replicate,List.length_cons,List.length_nil,CircuitEncoding.Code.field_length];omega
  have once (j : ℕ) (hj:j≤N.eval v):(headerTest (index_ k)).value (extend v j) m=true↔j=B:=by
    have idx:(index_ k).eval (extend v j)=j:=by simp [index_,Term.eval,extend]
    have S:InputState c (N.up.eval (extend v j)) m:=by simpa only [Term.lifted] using H
    have test:=header_value_ c N.up (index_ k) (extend v j) m S (by rw [idx,Term.lifted];exact hj)
    simpa only [idx] using test
  have second (j : ℕ) (hj:j≤N.up.eval V):
      (equalPublic N.up.up (gateField (index_ k).up) (index_ k).up (index_ (k+1))).value (extend V j) m=true↔j=g:=by
    have nv:N.up.up.eval (extend V j)=N.eval v:=by simp only [V,Term.lifted]
    have b_:(index_ k).up.eval (extend V j)=B:=by rw [Term.lifted];simp [V,index_,Term.eval,extend]
    have j_:(index_ (k+1)).eval (extend V j)=j:=by simp [index_,Term.eval,extend]
    have h_:(gateField (index_ k).up).eval (extend V j)=B+1+B:=by simp only [gateField,Term.plus,Term.eval,Bin.eval,b_]
    have H':Ready (memory (entries c)) m (N.up.up.eval (extend V j)) B:=nv ▸ H.memory_
    have yes:=public_iff H' (gateField (index_ k).up) (index_ k).up (index_ (k+1))
      (by rw [nv,b_];exact bound.1) (by rw [j_,Term.lifted];exact hj)
      (by rw [h_,b_,nv];unfold flagBase;omega)
    have val_:CompactWords.num (memory (entries c)) (B+1+B) B=g:=gate_header c
    rw [h_,b_,j_,val_] at yes
    exact yes.trans eq_comm
  have third (j : ℕ) (hj:j≤N.up.up.eval W):
      (rankBit N.up.up.up N.up.up.up (index_ (k+2))).value (extend W j) m=true↔j=u:=by
    have nv:N.up.up.up.eval (extend W j)=N.eval v:=by simp only [W,V,Term.lifted]
    have j_:(index_ (k+2)).eval (extend W j)=j:=by simp [index_,Term.eval,extend]
    have H':Ready (memory (entries c)) m (N.up.up.up.eval (extend W j)) B:=nv ▸ H.memory_
    have yes:=rank_value H' N.up.up.up (index_ (k+2)) le_rfl (by rw [j_,Term.lifted];exact hj)
    rw [j_,nv,CompactWords.total c (N.eval v) H.enough] at yes
    rw [yes,decide_eq_true_eq];exact eq_comm
  rw [frame,pick_value N _ _ v m B bound.1 once,pick_value N.up _ _ V m g (by rw [Term.lifted];exact bound.2.1) second,
    pick_value N.up.up _ F W m u (by dsimp [W,V];rw [Term.lifted,Term.lifted];exact bound.2.2) third]

end Paper7.CircuitLanguages.Relativized.CompactMemory
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.chosen




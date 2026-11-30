import Paper7.QuadraticVerifierPhysicalTable
import Paper7.QuadraticVerifierPhysicalEchelon
import Paper7.CircuitLanguageExactWidthCNFSegment

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter
open CircuitLanguages.Preparation.CountCompiler.GateCNF

theorem tabulated (N S src base : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (f : ℕ→Poly n)
    (dim:N.eval v=n) (fit:src.eval v+S.eval v*polyCells n≤base.eval v)
    (origin:∀r<S.eval v,∀j<polyCells n,old (src.eval v+r*polyCells n+j:ℕ)=Tape.atCell (f r) j):
    let b:=base.eval v;let s:=S.eval v;let W:=polyCells n
    let out:=rows 0 old ((machineRows N S src base).rows v)
    (∀t≤s,∀r<s,∀j<W,out (index b s W t r j)=slots f t r j) ∧ agree b out old:=by
  let p:=board N S base;let b:=base.eval v;let s:=S.eval v;let W:=polyCells n
  let model:=Cuboid.view old b s W (slots f)
  have gridB:p.base.eval v=b:=rfl
  have gridS:p.levels.eval v=s:=rfl
  have gridW:p.width.eval v=W:=(width_value N v).trans (congrArg polyCells dim)
  have gridT:p.times.eval v=s+1:=rfl
  have room:b+(s+1)*(s*W)=(scratch N S base).eval v:=by
    simp only [scratch,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value,dim,b,s,W]
  have input_:agree (p.base.eval v) old model:=view_before old b s W (slots f)
  have whole:=Cuboid.memory p (pattern N S src base) v (scratch N S base) old model
    (by rw [gridB,gridS,gridW,gridT,room]) input_ (by
      intro t ht r hr j hj
      have ht':t≤s:=by rw [gridT] at ht;omega
      have hr':r<s:=hr
      have hj':j<W:=hj.trans_eq gridW
      let V:=env v t r j
      obtain ⟨t_,r_,j_⟩:=selections v t r j
      have d:N.up.up.up.eval V=n:=(raised ..).trans dim
      have ci:=code_checked N.up.up.up S.up.up.up src.up.up.up base.up.up.up (tick k) (level k) (column k) V old f d
        (by simpa only [V,raised] using fit) (by simpa only [V,t_,raised] using ht')
        (by simpa only [V,r_,raised] using hr') (by simpa only [V,j_] using hj')
        (by simpa only [V,raised] using origin)
      simp only [V,raised,t_,r_,j_] at ci
      rw [gridB,gridS,gridW]
      exact ⟨ci.1,ci.2.trans (view_cell old b s W (slots f) t r j hr' hj').symm⟩)
  rw [gridB,gridS,gridW,gridT] at whole
  constructor
  · intro t ht r hr j hj
    exact (whole _ (inside b (s+1) s W t r j (by omega) hr hj)).trans (view_cell old b s W (slots f) t r j hr hj)
  · intro i hi
    exact (whole i (hi.trans_le (Nat.le_add_right ..))).trans ((view_before old b s W (slots f)) i hi).symm

def raw (qs : List (Poly n)):=qs.flatMap Tape.encode

theorem original_bit (qs : List (Poly n)) (i : ℕ) (hi:i<qs.length) (j : ℕ) (hj:j<polyCells n):
    NativeBinary.memory (raw qs) (i*polyCells n+j:ℕ)=Tape.atCell (entry qs i) j:=by
  have part:=segment_flat qs Tape.encode (polyCells n) (fun q _=>Tape.encode_length q) i hi
  have in_:j<(Tape.encode qs[i]).length:=hj.trans_eq (Tape.encode_length _).symm
  have read_:=segment_bit part j in_
  simpa only [raw,entry,List.getElem?_eq_getElem hi,Option.getD_some,Tape.encode,List.getElem_ofFn] using read_

def dimT:Term 2:=.var 0
def rowT:Term 2:=.var 1
def workBase:=rowT.times (widthT dimT)
def gaussian:Family 2:=machineRows dimT rowT (.constant 0) workBase
def parameters (n s : ℕ):Fin 2→ℕ:=fun i=>if i=0 then n else s
def outputPort:=((RecordSource.Physical.Producer.rear (2+gaussian.recordPrinter.scratch)).slot 3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem actual:∃C d : ℕ,∀(n : ℕ) (qs : List (Poly n)),∃t,t≤C*(n+qs.length+1)^d ∧
    let W:=polyCells n;let S:=qs.length;let B:=S*W
    let R:=run gaussian.machine (gaussian.boot (parameters n S) (NativeBinary.memory (raw qs))) t
    gaussian.machine.table[code (read R)]=none ∧
    (∀i<S,∀j<W,R.tape outputPort (index B S W S i j) 0=Tape.atCell (entry (sortedRows S qs) i) j) ∧
    (sortedRows S qs).filter curved=(echelon qs).quad ∧ (sortedRows S qs).filter (fun q=>!curved q)=(echelon qs).lin:=by
  obtain ⟨C,d,exec⟩:=gaussian.physical
  refine ⟨C,d,?_⟩;intro n qs
  let S:=qs.length;let W:=polyCells n;let v:=parameters n S;let old:=NativeBinary.memory (raw qs)
  have n_:dimT.eval v=n:=rfl
  have s_:rowT.eval v=S:=rfl
  have b_:workBase.eval v=S*W:=by rw [workBase,Term.times_value,width_value,n_,s_]
  obtain ⟨t,cap,mem,halt⟩:=exec v (n+S) (by intro i;unfold v parameters;split <;>omega) old
  have data:=tabulated dimT rowT (.constant 0) workBase v old (entry qs) n_ (by rw [s_,b_];change 0+S*W≤S*W;omega)
    (by intro i hi j hj;simpa only [Term.eval,Nat.zero_add] using original_bit qs i hi j hj)
  refine ⟨t,cap,halt,?_,(final_echelon qs).1,(final_echelon qs).2⟩
  intro i hi j hj
  have byte:=data.1 S le_rfl i hi j hj
  rw [b_,s_] at byte
  have fin:=final_row qs i hi
  exact (mem _).trans (byte.trans (congrArg (fun q=>Tape.atCell q j) fin))

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.actual

